#!/usr/bin/env python3
"""Check the `CONTEXT SUMMARY` that rocqchk / coqchk -o prints.

The checker itself fails on an ill-typed .vo.  It only *reports* axioms and
switched-off kernel checks, so this script fails on:
  - an axiom not in the package's list below;
  - anything relying on type-in-type, unsafe (co)fixpoints or assumed
    positivity;
  - a missing or incomplete summary, or a section this script does not know.

The axioms are those of every *loaded* module, Stdlib and Flocq included, so
the list is wider than what the theorems use.  Per-theorem footprints are
`Print Assumptions` + scripts/audit_axioms.sh (docs/category-c-policy.md).

Usage: check_rocqchk_log.py <log> <profile>     exit 0 ok, 1 violation
"""
# License: BSD-3-Clause (see LICENSE)
# AI assistance disclosure: AI-drafted; human review pending.
import re
import sys

REALS = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}
ALLOWED = {
    "rocq-spatial-algebra": set(),
    "rocq-qed-roots": REALS,
    "rocq-robust-geometric-predicates": REALS,
    "corpus": REALS,
}
THEORY_OK = {"Set is predicative", "Rewrite rules are not allowed"}
# Rocq >= 9.3 lists what `-indices-matter` (HoTT) would reject.  That is the
# default theory, not a switched-off check: `eq` itself is on the list.
IGNORED = {"Inductives relying on indices not mattering"}
UNSAFE = ("type-in-type", "unsafe (co)fixpoints", "positivity")


def summary(log):
    """{heading: [entries]} for each `* heading: ...` item after CONTEXT SUMMARY."""
    _, found, tail = log.partition("CONTEXT SUMMARY")
    items, entries = {}, None
    for line in tail.splitlines() if found else []:
        m = re.match(r"\* (.+?):\s*(.*)$", line)
        if m:
            entries = items.setdefault(m.group(1), [])
            if m.group(2) and m.group(2) != "<none>":
                entries.append(m.group(2).strip())
        elif entries is not None and line.startswith("    ") and line.strip():
            entries.append(line.strip())
        elif line.strip():
            entries = None
    return items


def short(axiom):
    """Stdlib.Logic.Classical_Prop.classic -> Classical_Prop.classic."""
    if axiom.startswith(("Stdlib.", "Coq.")):
        return ".".join(axiom.split(".")[-2:])
    return axiom


def main():
    log, profile = sys.argv[1:]
    items = summary(open(log, encoding="utf-8").read())
    errors = []
    if "Axioms" not in items:
        errors.append("no axiom list in the log: did the checker run with -o?")
    for word in UNSAFE:
        if not any(word in heading for heading in items):
            errors.append(f"no `{word}` line in the summary")
    for heading, entries in items.items():
        if heading in IGNORED:
            continue
        if heading == "Axioms":
            bad = [a for a in entries if short(a) not in ALLOWED[profile]]
        elif heading == "Theory":
            bad = [t for t in entries if t not in THEORY_OK]
        elif any(word in heading for word in UNSAFE):
            bad = entries
        else:
            bad = ["unknown section, even if it lists <none>"]
        errors += [f"{heading}: {b}" for b in bad]
    for e in errors:
        print(f"::error::[rocqchk] {profile}: {e}")
    if not errors:
        print(f"[rocqchk] OK: {profile}, {len(items['Axioms'])} axioms in the loaded context, no unsafe flags")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
