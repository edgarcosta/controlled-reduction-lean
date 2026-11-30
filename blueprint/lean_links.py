"""Write the source links for the Lean names of the blueprint.

Usage, from the repository root: python3 blueprint/lean_links.py OUT.js

For each \\lean{...} name in blueprint/src/content.tex, find the unique
declaration under PoleReduction/ with that fully qualified name, tracking the
enclosing namespaces line by line. OUT.js defines LEAN_DECLS, mapping each
name to its source line on GitHub, or to a code search when there is no
unique match; find/index.html redirects there. Every fallback is printed.
"""

import json
import pathlib
import re
import sys
import urllib.parse

REPO = "https://github.com/edgarcosta/controlled-reduction-lean"
DECL = re.compile(
    r"^\s*(?:@\[.*?\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|instance|class|inductive)\s+([^\s(:{\[]+)")
SCOPE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section|end)\b\s*(\S*)")


def declarations(path):
    """Yield (fully qualified name, line number) for each declaration in path."""
    scopes = []  # (kind, name), innermost last
    for number, line in enumerate(path.read_text().splitlines(), start=1):
        scope = SCOPE.match(line)
        if scope:
            kind, name = scope.groups()
            if kind == "end":
                if scopes:
                    scopes.pop()
            else:
                scopes.append((kind, name))
            continue
        decl = DECL.match(line)
        if decl:
            name = decl.group(1)
            if name.startswith("_root_."):
                yield name.removeprefix("_root_."), number
            else:
                prefix = [n for kind, n in scopes if kind == "namespace"]
                yield ".".join(prefix + [name]), number


def main(out):
    tex = pathlib.Path("blueprint/src/content.tex").read_text()
    names = [n.strip() for arg in re.findall(r"\\lean\{([^}]*)\}", tex) for n in arg.split(",")]
    found = {}
    for path in sorted(pathlib.Path("PoleReduction").rglob("*.lean")):
        for name, number in declarations(path):
            found.setdefault(name, []).append(f"{path.as_posix()}#L{number}")
    links = {}
    for name in names:
        places = found.get(name, [])
        if len(places) == 1:
            links[name] = f"{REPO}/blob/main/{places[0]}"
        else:
            last = name.rsplit(".", 1)[-1]
            query = (f"repo:edgarcosta/controlled-reduction-lean path:PoleReduction "
                     f"/(theorem|lemma|def|abbrev|structure|instance|class|inductive) {last}\\b/")
            links[name] = f"https://github.com/search?type=code&q={urllib.parse.quote(query)}"
            print(f"fallback to code search: {name} ({len(places)} definitions found)")
    pathlib.Path(out).write_text(f"const LEAN_DECLS = {json.dumps(links, indent=1)};\n")
    direct = sum(1 for url in links.values() if url.startswith(f"{REPO}/blob/"))
    print(f"{direct} of {len(links)} Lean names link to their source line")


if __name__ == "__main__":
    main(sys.argv[1])
