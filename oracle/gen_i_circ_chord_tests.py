#!/usr/bin/env python3
# =============================================================================
# oracle/gen_i_circ_chord_tests.py
# -----------------------------------------------------------------------------
# Checks for I_CIRC_CHORD (extracted I_line_arc_z, spec #964).
# Ground truth: the vm_compute witnesses of theories/CircularCookLineArcZ.v
# (claimId 0007-line-arc-z), each projected onto the wire by dropping the
# root tag:  ILAHit2 -> HIT 0 1, ILAHit1 RootPlus -> HIT 0,
# ILAHit1 RootMinus -> HIT 1, ILATouch -> TOUCH 0, ILAEmpty -> EMPTY,
# ILADecline -> DECLINE.  The generator does not re-prove them.
#
# Rows: lv_Z01..lv_Z25 (no Z17 / Z23 in the corpus), lv_T17z (the scaled
# integer twin of lv_T17q, which is omitted), the four reversal witnesses,
# one replay of lv_Z01, and the three grammar rejects (7.5, +7, 0x7) plus a
# short line and a missing line.
#
# Wire: I_CIRC_CHORD \n ax ay mx my cx cy \n px py qx qy
#
# Run from repo root:
#   python3 oracle/gen_i_circ_chord_tests.py > oracle/i_circ_chord_tests.txt
# Exit nonzero iff a reply differs; exit zero with SKIP if the binary is absent.
# =============================================================================
import os
import subprocess
import sys

BIN = os.environ.get("ORACLE_BIN", "oracle/oracle_bin")

violations = 0

# Arcs of the witness set: (start, mid, end).
U = ((-5, 0), (0, 5), (5, 0))      # zU_*  upper semicircle
L = ((5, 0), (0, -5), (-5, 0))     # zL_*  lower semicircle
R = ((0, 5), (5, 0), (0, -5))      # zR_*  right semicircle
Q = ((5, 0), (3, 4), (0, 5))       # zQ_*  quarter
MAJ = ((5, 0), (-5, 0), (0, 5))    # zMaj_* 270-degree major arc
RQ = ((0, 5), (3, 4), (5, 0))      # zRQ_* GEOS test_3d quarter
G = ((0, 0), (2, 2), (4, 0))       # zG_*  GEOS test 30


def rev(arc):
    return (arc[2], arc[1], arc[0])


# (label, chord P, chord P1, arc, expected wire reply)
ROWS = [
    ("lv_Z01", (-5, 4), (5, 4), U, "HIT 0 1"),
    ("lv_Z02", (0, 4), (5, 4), U, "HIT 0"),
    ("lv_Z03", (-5, 5), (5, 5), U, "TOUCH 0"),
    ("lv_Z04", (-5, 6), (5, 6), U, "EMPTY"),
    ("lv_Z05", (-5, -4), (5, -4), U, "EMPTY"),
    ("lv_Z06", (-1, 4), (1, 4), U, "EMPTY"),
    ("lv_Z07", (3, 4), (3, 0), U, "HIT 1"),
    ("lv_Z08", (-5, 0), (5, 0), L, "HIT 0 1"),
    ("lv_Z09", (5, 5), (5, 0), R, "TOUCH 0"),
    ("lv_Z10", (0, 10), (0, 5), R, "HIT 1"),
    ("lv_Z11", (-5, 4), (5, 4), MAJ, "HIT 1"),
    ("lv_Z12", (-5, -4), (5, -4), MAJ, "HIT 0 1"),
    ("lv_Z13", (-6, 0), (6, 0), U, "HIT 0 1"),
    ("lv_Z14", (1, 5), (5, 5), U, "EMPTY"),
    ("lv_Z15", (-5, 5), (5, 5), L, "EMPTY"),
    ("lv_Z16a", (0, 1), (1, 1), ((0, 0), (1, 0), (2, 0)), "DECLINE"),
    ("lv_Z16b", (1, 1), (1, 1), U, "DECLINE"),
    ("lv_Z16c", (0, 1), (1, 1), ((0, 0), (0, 0), (1, 1)), "DECLINE"),
    ("lv_Z16d", (0, 1), (1, 1), ((5, 0), (-5, 0), (5, 0)), "DECLINE"),
    ("lv_T17z", (3, 0), (3, 5), ((5, 0), (3, 4), (0, 5)), "HIT 0"),
    ("lv_Z18", (0, -5), (0, 6), Q, "HIT 0"),
    ("lv_Z19", (1, 0), (3, 4), G, "HIT 0"),
    ("lv_Z20", (4, 5), (4, -5), R, "HIT 0 1"),
    ("lv_Z21", (4, 5), (4, -5), RQ, "HIT 1"),
    ("lv_Z22", (4, 5), (4, 0), R, "HIT 1"),
    ("lv_Z24", (5, 0), (5, 5), Q, "TOUCH 0"),
    ("lv_Z25", (5, 0), (0, 0), Q, "HIT 1"),
    # Reversals: chord reversal keeps HIT 0 1 and swaps HIT 0 <-> HIT 1;
    # arc reversal only swaps a root tag, invisible on the wire.
    ("lv_Z01_rev", (5, 4), (-5, 4), U, "HIT 0 1"),
    ("lv_Z02_rev", (5, 4), (0, 4), U, "HIT 1"),
    ("lv_Z10_arcrev", (0, 10), (0, 5), rev(R), "HIT 1"),
    ("lv_Z11_arcrev", (-5, 4), (5, 4), rev(MAJ), "HIT 1"),
]


def emit(s=""):
    print(s)


def run_raw(stdin):
    out = subprocess.run([BIN], input=stdin, capture_output=True, text=True)
    if out.returncode != 0:
        return f"ERR rc={out.returncode} {out.stderr.strip()}"
    return out.stdout.strip().splitlines()[-1] if out.stdout.strip() else "ERR empty"


def run(p, p1, arc):
    (ax, ay), (mx, my), (cx, cy) = arc
    stdin = (f"I_CIRC_CHORD\n{ax} {ay} {mx} {my} {cx} {cy}\n"
             f"{p[0]} {p[1]} {p1[0]} {p1[1]}\n")
    return run_raw(stdin)


def expect(label, got, want):
    global violations
    if got != want:
        violations += 1
        emit(f"!! {label}: got {got!r} want {want!r}")
    else:
        emit(f"ok {label}: {got}")


def main():
    if not os.path.isfile(BIN):
        emit(f"SKIP: {BIN} not built (oracle/oracle_bin is gitignored).")
        emit("Build via the pinned toolchain, then re-run.")
        return 0

    emit("# I_CIRC_CHORD I_line_arc_z (CircularCookLineArcZ.v)")
    for label, p, p1, arc, want in ROWS:
        expect(label, run(p, p1, arc), want)

    a = run((-5, 4), (5, 4), U)
    b = run((-5, 4), (5, 4), U)
    expect("replay lv_Z01 (first call)", a, "HIT 0 1")
    expect("replay lv_Z01 (second call)", b, "HIT 0 1")

    expect("NAN decimal", run_raw("I_CIRC_CHORD\n-5 0 0 5 5 0\n7.5 4 5 4\n"), "NAN")
    expect("NAN leading plus", run_raw("I_CIRC_CHORD\n-5 0 0 5 5 0\n+7 4 5 4\n"), "NAN")
    expect("NAN hex", run_raw("I_CIRC_CHORD\n-5 0 0 5 5 0\n0x7 4 5 4\n"), "NAN")
    expect("NAN short arc line", run_raw("I_CIRC_CHORD\n-5 0 0 5 5\n-5 4 5 4\n"), "NAN")
    expect("NAN missing chord line", run_raw("I_CIRC_CHORD\n-5 0 0 5 5 0\n"), "NAN")

    if violations:
        emit(f"::error::I_CIRC_CHORD differs from {violations} locked witness(es).")
        return 1
    emit(f"I_CIRC_CHORD: {len(ROWS)} witnesses, replay and grammar rejects ok.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
