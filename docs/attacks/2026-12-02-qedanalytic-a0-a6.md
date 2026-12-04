<!-- doc-kind: finding
date: 2026-12-02
Provenance: 93ca159ecdab3c057665b54b9d20250e0e2c0b9e
Theorems: `QedAnalyticBoxMap.v : imap_sound`, `QedAnalyticBoxMap.v : imap_wf`, `QedAnalyticPi.v : pi_lo_cert_sound`, `QedAnalyticPi.v : pi_hi_cert_sound`, `QedAnalyticPi.v : PI_encl`, `QedAnalyticExp.v : exp_small_encl`, `QedAnalyticExp.v : exp_encl_sound`, `QedAnalyticExp.v : exp_check_sound`, `QedAnalyticTail.v : tail_exp_majorant`, `QedAnalyticTail.v : term_majorant`, `QedAnalyticTail.v : tail_term`, `QedAnalyticPhi.v : Phi_remainder`, `QedAnalyticPhi.v : Phi_majorant`, `QedAnalyticPhi.v : moment_tail`, `QedAnalyticLocalInt.v : RInt_of_Lip`, `QedAnalyticLocalInt.v : Phi_lip`, `QedAnalyticLocalInt.v : moment_RInt`, `QedAnalyticMoment.v : moment_check_sound`, `QedAnalyticMoment.v : m0_finite_encl`, `QedAnalyticExport.v : mom_RIntInf`, `QedAnalyticExport.v : mom_encl_box`, `QedAnalyticExport.v : jensen_in_box`, `QedAnalyticExport.v : J20_in_box`
-->
# Hunt: qedanalytic rungs A0 (box under rational maps), A1 (exp enclosure), A2 (π enclosure), A3 (Φ and truncation), A4 (moment tails), A5 (finite moment parts), A6 (export)

Layer `qedanalytic` of `qedinterval → qedpoly → qedroots → qedanalytic → qedjensen`
(programme: `2026-11-20-jensen-hyperbolicity-certificate.md`). First code in
the layer. Its interface is fixed by `QedInterval.v`: produce `in_box p b`
for the real J^{d,n}_Ξ coefficients.

Provenance: Rocq 9.2, Flocq 4.2.2 (opam switch `nts-flocq`), base commit
93ca159. All eight probes compile with `Print Assumptions` limited to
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
| A3 | Φ(t) = Σ_{n≥1} φ_n(t) is a real function on [0,∞): domination \|φ_n\| ≤ A(t)n⁴exp(−πn²e^{4t}), ratio ≤ 1/10 for n ≥ 1, t ≥ 0 (needs only π > 3 and e⁹ ≥ 172 from the series), geometric tail ⇒ Cauchy ⇒ limit via Stdlib `R_complete` (clean). `Phi` is 0 for t < 0 by definition (Ξ only uses t ≥ 0) | QED | `docs/h1-vacuity/QedAnalyticPhi.v : Phi_cauchy`, `Phi_cv` |
| A3 | truncation remainder: \|Φ(t) − Σ_{n≤N} φ_n(t)\| ≤ (10/9)·A(t)(N+1)⁴exp(−π(N+1)²e^{4t}) for t ≥ 0 | QED | `Phi_remainder` |
| A3 | summed majorant: \|Φ(t)\| ≤ C_Φ·e^{9t}exp(−πe^{4t}), C_Φ = (10/9)(2π²+3π) ≤ 33 | QED | `Phi_majorant`, `Cphi_le_33` |
| A3+A4 | tails of Φ's moments: if ∫_T^∞ t^{2k}Φ exists then its absolute value is ≤ C_Φ·term(k,9,π,T)/λ; instance \|∫₁^∞ t⁴Φ(t)dt\| ≤ 2·10⁻⁷² | QED | `moment_tail`, `moment_tail_instance` |
| A3 | cost note: `simpl` on `Q2R (4 # 10^74)` did not terminate in 100 s (it unfolds the power); `cbn [Qnum Qden]` plus a `vm_compute` equation for the constant is instant | finding (ok) | `moment_tail_instance` |
| A4 | scope: the sum over n is now discharged by A3. Existence of the improper integral (`RIntInf` of t^{2k}Φ) is still a hypothesis: it needs local integrability of Φ on [0, X], which is the same tagged-sum/derivative-bound machinery as A5 | open (by design) | — |
| A5a | Lipschitz ⇒ `RInt`: `LipIntFTC`'s dyadic antiderivative plus `tagged_ftc_lip` give the tagged integral on every [a,b] strictly inside a Lipschitz window | QED | `docs/h1-vacuity/QedAnalyticLocalInt.v : RInt_of_Lip` |
| A5a | φ_n is differentiable with \|φ_n'\| ≤ K_c·e^{13Y}·n⁶exp(−πn²) on [0,Y]; Σ n⁶exp(−πn²) ≤ 2 (ratio ≤ 1/2); so Φ is Lipschitz on [0,Y] | QED | `phi_deriv`, `phi_deriv_bound`, `Phi_lip` |
| A5a | local integrability: for 0 ≤ a ≤ b, t^{2k}Φ(t) has an `RInt` integral on [a,b] (through t^{2k}Φ(\|t\|), Lipschitz on [−1, b+1]). Discharges the A3/A4 "integral exists on [0,X]" hypothesis; existence of the improper integral over [0,∞) itself is A6 | QED | `moment_RInt` |
| A5b | cellwise enclosure: on [x,y] ⊂ [0,1], each of 2π²n⁴t^{2k}e^{9t}E_n(t) and 3πn²t^{2k}e^{5t}E_n(t) is a product of four nonnegative monotone factors (E_n decreasing), enclosed by its values at the cell ends; n = 1,2,3 explicit, n ≥ 4 by the A3 remainder; cells glued by `RInt_chasles` with A5a for existence. No derivative bounds | QED | `docs/h1-vacuity/QedAnalyticMoment.v : nterm_sound`, `Rm_sound`, `gsum_sound`, checker `moment_check_sound` |
| A5b | instance: 0.037 ≤ ∫₀¹Φ ≤ 0.090 (64 cells; true value 0.0621400973 by Simpson, 20000 nodes) | QED | `m0_finite_encl` |
| A5b | width/cost (first order: width ≈ 3.4/c, relative ≈ 54/c for k = 0): see table below. d = 2 needs relative ≈ 0.5% per moment (Turán margins of γ_k = k!·m_k/(2k)! are 7.0%, 5.9%, 5.2%, 4.6%, 4.1% for n = 0..4), i.e. ≈ 11k cells at ≈ 0.14 s/cell ≈ 26 min `vm_compute` plus the same again at `Qed`. Reachable but expensive; a second-order rule (midpoint with a cellwise f'' bound from the same monotone pieces) would need ≈ 100–200 cells | finding (warn) | table |
| A5b | cost note 3: precision coupling. `exp_encl` rounds to an ABSOLUTE grid 2^−p, so the inversion bound for exp(−16π) ≈ 10⁻²² came out ≈ 2^−p; times the remainder's ≈ 4.6·10⁷ coefficient it gave 1.6·10⁻⁷ at p = 48 and 10⁻² at p = 32. `Rm_q` now uses p = 200 once | finding (ok) | `Rm_q` |
| A5b | cost note 4: a `match` on `exp_encl` at concrete arguments without a `return` clause made elaboration normalize the call (9 s for `Rm_q`, 27 s for `moment_encl`); explicit `return` annotations make both instant. File 77 s → 21 s | finding (ok) | `QedAnalyticMoment.v` header |
| normalisation | with Φ as defined here (no factor 2), 8·∫₀^∞Φ = 0.49712… = ξ(1/2): the Pólya/de Bruijn–Newman form is H₀(x) = ∫₀^∞Φ(t)cos(xt)dt = Ξ(x/2)/8, not "Ξ(x) = 2∫Φcos". Jensen hyperbolicity is invariant under γ_k ↦ c·r^k·γ_k, so the certificate target is unchanged; the qedjensen hand-off must use this form | finding (ok) | numeric check, this session |
| A6 | decay on [1,∞): \|t^{2k}Φ(t)\| ≤ K_k·e^{−λ_k(t−1)}, λ_k = 4πe⁴ − 9 − 2k > 0 for k ≤ 100 (e⁴ ≥ 33 from the series) | QED | `docs/h1-vacuity/QedAnalyticExport.v : fk_decay`, `lam1_pos`, `seg_bound` |
| A6 | the moments exist: J_n = ∫₀^{n+1} as an explicit value (`lipF` of A5a's Lipschitz bound) is Cauchy, `mom k` is its `R_complete` limit, `RIntInf (t^{2k}Φ) 0 (mom k)`, and \|∫₀^T − mom k\| ≤ (K_k/λ_k)e^{−λ_k(T−1)}. Discharges A4's existence hypothesis | QED | `mom_RIntInf`, `mom_near` |
| A6 | moment boxes: A5b finite box widened by a rational tailQ k ≥ K_k/λ_k (≈ 3·10⁻⁷³ at k = 0) | QED | `mom_encl_box`, `mboxes_sound` |
| A6 | export: A0's `imap` with rational weights w(d,n,j) = C(d,j)(n+j)!/(2(n+j))! gives `in_box` for JcoefH0 d n j = w(d,n,j)·mom(n+j), for n + d ≤ 100. These are the Jensen coefficients of H₀ = Ξ(x/2)/8, not of Ξ: Ξ's are 8·4^{n+j} times larger. Hyperbolicity is unchanged by that factor | QED | `jensen_in_box` |
| A6 | instance J^{2,0} (64 cells per moment): certified, well-formed box c₀ ∈ [0.0374, 0.0900], c₁ ∈ [2.95·10⁻⁴, 1.25·10⁻³], c₂ ∈ [7.1·10⁻⁷, 3.6·10⁻⁶]; true values 0.0621, 7.18·10⁻⁴, 1.93·10⁻⁶. The box admits a negative discriminant (true c₁² − 4c₀c₂ ≈ 3.6·10⁻⁸, a 7% margin), so `box_cert` cannot accept it: the pipeline is complete, the width is not | QED (pipeline) / warn (width) | `J20_in_box` |
| A6 | cost note 5: `simpl in E` on `mboxes` tried to reduce `moment_encl` on symbolic arguments and did not finish in 2 min; `cbn [mboxes]` is instant | finding (ok) | `mboxes_sound` |
| A6 | cost note 6: an instance stated through a wrapper constant (`J20 := …`, `J20_ok := match J20 …`) passed every tactic but its `Qed` did not finish in 25 min: `destruct J20 eqn:E` / `unfold J20_ok in H` leave conversions the kernel settles by evaluating `mboxes` lazily, outside the VM. Stating it on the explicit term through generic `okf` / `imapf` lemmas (case analysis on a variable) makes the file 85 s | finding (ok) | `okf_some`, `imapf_some` |

A5b width/cost table (`vm_compute` of `moment_encl k c`, this session; `Qed`
re-check roughly doubles the time; truth by Simpson with 20000 nodes):

| k | cells c | certified box for ∫₀¹ t^{2k}Φ | width | relative | contains truth | time |
|---|---|---|---|---|---|---|
| 0 | 64 | [0.037, 0.090] (`m0_finite_encl`, QED) | 5.3·10⁻² | 85% | yes (0.0621400973) | 9 s |
| 0 | 256 | [0.0556949832, 0.0687778119] | 1.31·10⁻² | 21% | yes | 37 s |
| 0 | 1024 | [0.0605112170, 0.0637810200] | 3.27·10⁻³ | 5.3% | yes | 146 s |
| 1 | 256 | [6.043352·10⁻⁴, 8.379315·10⁻⁴] | 2.34·10⁻⁴ | 33% | yes (7.1787·10⁻⁴) | 37 s |
| 2 | 256 | [1.91378·10⁻⁵, 2.74759·10⁻⁵] | 8.34·10⁻⁶ | 36% | yes (2.3147·10⁻⁵) | 37 s |

Cost is ≈ 0.14 s per cell, linear in c; width is ∝ 1/c. Extrapolated: 0.5%
relative (d = 2 at n = 0) needs c ≈ 11k, ≈ 26 min per moment for `vm_compute`.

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
rocq c $P docs/h1-vacuity/QedAnalyticPhi.v        # A3, 4 s (imports A2, A4)
for f in LipInt LipIntFTC TaggedIntegralChange; do rocq c -Q theories NTS.Proofs theories/$f.v; done
rocq c $P docs/h1-vacuity/QedAnalyticLocalInt.v   # A5a, 6 s
rocq c $P docs/h1-vacuity/QedAnalyticMoment.v     # A5b, 21 s (64-cell instance)
rocq c $P docs/h1-vacuity/QedAnalyticBoxMap.v     # A0 again, with $P (A6 imports it as QedProbe)
rocq c $P docs/h1-vacuity/QedAnalyticExport.v     # A6, 85 s (J^{2,0} instance)
```

All eight are host-lane probes. `scripts/hunt_probe_smoke.sh` covers only the
Flocq lane; CI compiles these eight in the `host-probes` job via
`scripts/host_probe_smoke.sh` (or locally: `make host-probes`), which also
fails on any Print Assumptions axiom outside the Stdlib-Reals allowlist.

## Remaining qedanalytic rungs

Order: A5c second-order rule (midpoint with a cellwise f'' bound from the
same monotone pieces), so that J^{2,n} boxes are narrow enough for
`box_cert` at ≈ 100–200 cells instead of ≈ 11k; then qedjensen. The representation
H₀(x) = ∫₀^∞Φ(t)cos(xt)dt = Ξ(x/2)/8 stays a named input owned by qedjensen. The Davenport–Heilbronn control needs its own enclosure rung,
because it has no Φ-type kernel.

SUMMARY ok=32 warn=3 bug=0

OUTCOME: QED (A0–A6): certified Jensen coefficient boxes for the moments of Φ exist end to end. Width is first order (warn: d = 2 needs ≈ 11k cells per moment, or A5c). The A2 toolchain risk is resolved without a QEX:
Stdlib's arctan route to π is classical, but the cos route is clean and
tunable. Layer qedanalytic stays OPEN.
