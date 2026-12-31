#!/usr/bin/env python3
"""Every packaging/*/*.opam accepts exactly the Coq/Rocq versions CI builds.

Compares the image list in .github/workflows/package-matrix.yml with the
bounds in each opam file, and requires a workflow that calls the matrix for
each package and runs on PRs and pushes that touch a source in its MANIFEST.
Pure text; no Rocq needed.

Exit: 0 consistent, 1 mismatch.
"""
# License: BSD-3-Clause (see LICENSE)
# AI assistance disclosure: AI-drafted; human review pending.
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WORKFLOWS = ROOT / ".github" / "workflows"
IMAGE = re.compile(r"^\s*- (?:coqorg/coq|rocq/rocq-prover):(\d+)\.(\d+)\s*$", re.M)
BOUND = r'"%s"\s*\{>= "(\d+)\.(\d+)" & < "(\d+)\.(\d+)~"\}'


def accepted(opam, dep):
    """Minor versions accepted by the one `dep` bound, or None if unreadable."""
    found = re.findall(BOUND % dep, opam)
    if len(found) != 1:
        return None
    major, low, major_end, end = map(int, found[0])
    if major != major_end:
        return None
    return {(major, minor) for minor in range(low, end)}


def triggers(workflow, event):
    """The corpus sources in the `paths:` filter of one event."""
    block = re.search(r"(?m)^  %s:\n((?:    .*\n)+)" % event, workflow)
    return set(re.findall(r"(?m)^\s*- '(theories[^']*)'$", block.group(1))) if block else set()


def main():
    errors = []
    images = IMAGE.findall((WORKFLOWS / "package-matrix.yml").read_text(encoding="utf-8"))
    tested = {(int(a), int(b)) for a, b in images}
    callers = [p.read_text(encoding="utf-8") for p in WORKFLOWS.glob("package-*.yml")]
    opams = sorted((ROOT / "packaging").glob("*/*.opam"))
    if not tested or not opams:
        errors.append("no matrix images or no opam files found")
    for path in opams:
        text = re.sub(r"(?m)#.*$", "", path.read_text(encoding="utf-8"))
        coq, rocq = accepted(text, "coq"), accepted(text, "rocq-core")
        if coq is None or rocq is None:
            errors.append(f'{path.name}: need one `>= "X.Y" & < "X.Z~"` bound each on coq and rocq-core')
        elif coq | rocq != tested:
            diff = sorted((coq | rocq) ^ tested)
            errors.append(f"{path.name}: accepted and tested versions differ on "
                          + ", ".join("%d.%d" % v for v in diff))
        call = re.compile(r"(?m)^\s*package: %s$" % re.escape(path.stem))
        caller = next((c for c in callers if call.search(c)), None)
        if caller is None:
            errors.append(f"{path.name}: no workflow calls package-matrix.yml for it")
            continue
        manifest = (path.parent / "MANIFEST").read_text(encoding="utf-8")
        sources = set(re.findall(r"(?m)^theories\S*\.v$", manifest))
        for event in ("pull_request", "push"):
            diff = sources ^ triggers(caller, event)
            if diff or not sources:
                errors.append(f"{path.name}: MANIFEST and the `{event}` paths differ on "
                              + (", ".join(sorted(diff)) or "nothing: MANIFEST lists no source"))
    for e in errors:
        print(f"[package-matrix] {e}", file=sys.stderr)
    if not errors:
        print(f"[package-matrix] OK: {len(opams)} packages, {len(tested)} versions")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
