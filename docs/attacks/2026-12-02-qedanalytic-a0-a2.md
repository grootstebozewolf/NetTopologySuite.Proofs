# Hunt: qedanalytic rungs A0 (box under rational maps), A1 (exp enclosure), A2 (π enclosure)

Layer `qedanalytic` of `qedinterval → qedpoly → qedroots → qedanalytic → qedjensen`
(programme: `2026-11-20-jensen-hyperbolicity-certificate.md`). First code in
the layer. Its interface is fixed by `QedInterval.v`: produce `in_box p b`
for the real J^{d,n}_Ξ coefficients.

Provenance: Rocq 9.2, Flocq 4.2.2 (opam switch `nts-flocq`), base commit
93ca159. All three probes compile with `Print Assumptions` limited to
`sig_not_dec`, `sig_forall_dec`, `functional_extensionality_dep`.

| rung | claim | OUTCOME | artifact |
|---|---|---|---|
| A0 | `in_box p b → in_box (M p) (imap M b)` for any exact rational M (rows paired positionally, so no length hypothesis needed) | QED | `docs/h1-vacuity/QedAnalyticBoxMap.v : imap_sound` |
| A0 | non-vacuity: `box_wf b → box_wf (imap M b)`, so the image box is inhabited | QED | `imap_wf`, `imap_inhabited` |
| A2 risk | Stdlib π lemmas: `PI_ineq`, `PI2_3_2`, `PI2_1`, `PI2_lower_bound`, `Alt_PI_eq` print `classic`; `Alt_PI_ineq`, `pre_cos_bound`, `pi2_int`, `cos_pi2`, `cos_PI2`, `cos_gt_0`, `cos_le_0` are clean. The tunable series bound reaches `PI` only through the arctan bridge `Alt_PI_eq` | finding (warn) | `Print Assumptions` run, this session |
| A2 | classic-free route through cos: q ∈ [0,2] and `cos_approx q (2n+1) > 0` give 2q < π; `cos_approx q (2n+2) < 0` gives π < 2q. Taylor sums are evaluated exactly in Q (factorials in Z) | QED | `docs/h1-vacuity/QedAnalyticPi.v : pi_lo_cert_sound`, `pi_hi_cert_sound` |
| A2 | instance: 3.14159265 < π < 3.14159266 (Taylor order n = 5, `vm_compute`, about 3 s for the whole file) | QED | `PI_encl` |
| A1 | series-only tail bound: for y ≥ 0 and c = y^(k+1)/(k+1)! < 1, `E1 y k ≤ exp y ≤ E1 y k / (1 − c)` (from E1 y (k+1+N) ≤ E1 y k + c·E1 y N and k!·N! ≤ (k+N)!; no Lagrange remainder, no `classic`) | QED | `docs/h1-vacuity/QedAnalyticExp.v : exp_small_encl` |
| A1 | `exp_encl x k m p` for any rational x: reduce by 2^m, then m squarings rounded outward to the grid 2^−p; for x < 0, invert. Returns `None` when c ≥ 1 or the lower bound collapses; `Some` is always sound | QED | `exp_encl_sound`, checker `exp_check_sound` |
| A1 | instances: e ∈ [2.718281828, 2.718281829] (k=12, m=4, p=64; width 1.6·10⁻¹⁸); exp(−100) ∈ [3.720075976, 3.720075977]·10⁻⁴⁴ (k=16, m=10, p=400; relative width 2·10⁻²⁶, `vm_compute` 1.4 s) | QED | `exp1_encl`, `expm100_encl` |
| A1 | cost note: proving an instance by `eexists` on the computed witnesses made `Qed` take 82 s, because the kernel re-reduces them lazily. Stating it as a boolean checker (`exp_check … = true` by `vm_compute; reflexivity`) brings the whole file to 6 s. A5 should use the checker form from the start | finding (ok) | `exp_check` |

Compile:

```
eval $(opam env --switch=nts-flocq)
make -f Makefile.gen theories/QedInterval.vo
rocq c -Q theories NTS.Proofs docs/h1-vacuity/QedAnalyticBoxMap.v
rocq c docs/h1-vacuity/QedAnalyticPi.v          # Stdlib only
rocq c -Q theories NTS.Proofs theories/ExpSeriesClean.v   # full-lane only
rocq c -Q theories NTS.Proofs docs/h1-vacuity/QedAnalyticExp.v
```

All three are host-lane probes. They do not need `scripts/hunt_probe_smoke.sh`,
which covers only the Flocq lane.

## Remaining qedanalytic rungs

Order: A4 moment tail → A3 Φ truncation → A5 finite
moment part (the cost/width QEX risk) → A6 export through `imap`. The
Pólya representation Ξ(x) = 2∫₀^∞ Φ(t)cos(xt)dt stays a named input owned by
qedjensen. The Davenport–Heilbronn control needs its own enclosure rung,
because it has no Φ-type kernel.

SUMMARY ok=8 warn=1 bug=0

OUTCOME: QED (A0, A1, A2). The A2 toolchain risk is resolved without a QEX:
Stdlib's arctan route to π is classical, but the cos route is clean and
tunable. Layer qedanalytic stays OPEN.
