# Hunt: qedanalytic rungs A0 (box under rational maps), A1 (exp enclosure), A2 (π enclosure), A4 (moment tails)

Layer `qedanalytic` of `qedinterval → qedpoly → qedroots → qedanalytic → qedjensen`
(programme: `2026-11-20-jensen-hyperbolicity-certificate.md`). First code in
the layer. Its interface is fixed by `QedInterval.v`: produce `in_box p b`
for the real J^{d,n}_Ξ coefficients.

Provenance: Rocq 9.2, Flocq 4.2.2 (opam switch `nts-flocq`), base commit
93ca159. All four probes compile with `Print Assumptions` limited to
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
| A1 | cost note 2: `expS` now applies `Qred` after each addition (same rational, `Q2R_Qred`). Unreduced sums multiply denominators: at k = 16 and an argument with a 10¹⁷ denominator, 9024 vs 1055 bits, and `exp_check` at −π_lo·e4_lo drops from 19 s to 2 s | finding (ok) | `Q2R_expS` |
| A4 | generic tail: if `RIntInf f T I` and \|f t\| ≤ K·e^{−λ(t−T)} for t ≥ T, λ > 0, then \|I\| ≤ K/λ (majorant integrated by the clean tagged FTC) | QED | `docs/h1-vacuity/QedAnalyticTail.v : tail_exp_majorant` |
| A4 | pointwise majorant of one Φ term, without ln: for t ≥ T > 0 and a, j ≥ 0, t^{2k}e^{jt}exp(−a·e^{4t}) ≤ [T^{2k}e^{jT}exp(−a·e^{4T})]·e^{−λ(t−T)}, λ = 4a·e^{4T} − j − 2k/T (e^{4s} ≥ 1+4s, t ≤ T·e^{s/T}) | QED | `term_majorant`, combined: `tail_term` |
| A4 | instance: T = 1, k = 2, j = 9, a = π: any f dominated by t⁴e^{9t}exp(−πe^{4t}) on [1,∞) has \|∫₁^∞ f\| ≤ 4·10⁻⁷⁴ (true value of the bound ≈ 3.874·10⁻⁷⁴; uses `PI_encl` and three `exp_check`s, file 7.8 s) | QED | `tail_instance` |
| A4 | scope: existence of the improper integral and the sum over n are hypotheses here (`RIntInf`, pointwise domination). Discharging them is A3 (Φ as a convergent series with a summed majorant) and A6 | open (by design) | — |

Compile:

```
eval $(opam env --switch=nts-flocq)
make -f Makefile.gen theories/QedInterval.vo
for f in ExpSeriesClean LogRpowClean TaggedIntegral; do   # full-lane only
  rocq c -Q theories NTS.Proofs theories/$f.v; done
P="-Q theories NTS.Proofs -Q docs/h1-vacuity QedProbe"
rocq c $P docs/h1-vacuity/QedAnalyticBoxMap.v     # A0, 1.4 s
rocq c $P docs/h1-vacuity/QedAnalyticPi.v         # A2, 4 s (Stdlib only)
rocq c $P docs/h1-vacuity/QedAnalyticExp.v        # A1, 5 s
rocq c $P docs/h1-vacuity/QedAnalyticTail.v       # A4, 8 s (imports A1, A2)
```

All four are host-lane probes. They do not need `scripts/hunt_probe_smoke.sh`,
which covers only the Flocq lane.

## Remaining qedanalytic rungs

Order: A3 Φ truncation (summed majorant over n, feeding `tail_term`) → A5 finite
moment part (the cost/width QEX risk) → A6 export through `imap`. The
Pólya representation Ξ(x) = 2∫₀^∞ Φ(t)cos(xt)dt stays a named input owned by
qedjensen. The Davenport–Heilbronn control needs its own enclosure rung,
because it has no Φ-type kernel.

SUMMARY ok=13 warn=1 bug=0

OUTCOME: QED (A0, A1, A2, A4). The A2 toolchain risk is resolved without a QEX:
Stdlib's arctan route to π is classical, but the cos route is clean and
tunable. Layer qedanalytic stays OPEN.
