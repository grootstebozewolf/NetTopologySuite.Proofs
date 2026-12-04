(* QedAnalyticLocalInt.v -- qedanalytic rung A5a: local integrability of the
   moment integrands t^(2k) Phi(t).

   Layer `qedanalytic` of the qed chain
       qedinterval -> qedpoly -> qedroots -> qedanalytic -> qedjensen.

   A3/A4 left "the integral exists" as a hypothesis.  This file discharges
   it on every finite window:

   1. `RInt_of_Lip`: a function Lipschitz on [lo, hi] has a tagged (RInt)
      integral on every [a, b] with lo < a <= b < hi.  The antiderivative is
      LipIntFTC's `lipF` (dyadic Lipschitz integral, three-axiom), the bridge
      is TaggedIntegral's `tagged_ftc_lip`.
   2. `phi_deriv`, `phi_deriv_bound`: phi_n is differentiable, and on [0, Y]
      |phi_n'| <= Kc e^(13Y) n^6 exp(-pi n^2).
   3. `Phi_lip`: Phi is Lipschitz on [0, Y] with constant
      2 Kc e^(13Y) (the n^6 exp(-pi n^2) series has ratio <= 1/2).
   4. `moment_RInt`: for 0 <= a <= b, t^(2k) Phi(t) has an RInt integral on
      [a, b]  (through t^(2k) Phi(|t|), Lipschitz on [-1, b+1]).

   The constants are crude on purpose: they only feed existence.  The
   enclosure (A5b) uses cellwise monotone bounds, not these constants.

   Probe lane (docs/h1-vacuity/); not in _CoqProject.full.
   Compile (after LipInt, LipIntFTC and the earlier qedanalytic probes):
     rocq c -Q theories NTS.Proofs -Q docs/h1-vacuity QedProbe docs/h1-vacuity/QedAnalyticLocalInt.v

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted; not yet human-reviewed.
     Assisted-by: Claude
*)
From Stdlib Require Import Reals Lra Lia.
From NTS.Proofs Require Import ExpSeriesClean TaggedIntegral LipInt LipIntFTC.
From QedProbe Require Import QedAnalyticTail QedAnalyticPhi.

Local Open Scope R_scope.

(* ------------------------------------------------------------------ *)
(* 1. Lipschitz => RInt (interior windows).                            *)

Theorem RInt_of_Lip f lo hi L a b (HL : 0 <= L) (Hlip : Lip f lo hi L) :
  lo < a -> a <= b -> b < hi -> exists I, RInt f a b I.
Proof.
  intros Ha Hab Hb.
  exists (lipF f lo hi L HL Hlip b - lipF f lo hi L HL Hlip a).
  apply (tagged_ftc_lip _ f a b L Hab).
  - intros x Hx. apply lip_ftc. lra.
  - intros x y Hx Hy. apply Hlip; lra.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. phi_n is differentiable, with a crude derivative bound.          *)

Lemma dpl_expc c x : derivable_pt_lim (fun t => exp (c * t)) x (c * exp (c * x)).
Proof.
  apply (dpl_ext (fun t => exp (c * (t - 0))) _ _ (c * exp (c * (x - 0))));
    [intros; now rewrite Rminus_0_r|now rewrite Rminus_0_r|apply dpl_exp_aff].
Qed.

Lemma dpl_E c x :
  derivable_pt_lim (fun t => exp (- (c * exp (4 * t)))) x
    (exp (- (c * exp (4 * x))) * - (c * (4 * exp (4 * x)))).
Proof.
  apply (dpl_ext (fun t => exp (- (c * exp (4 * t)))) _ _
           (exp (- (c * exp (4 * x))) * - (c * (4 * exp (4 * x))))); [reflexivity|reflexivity|].
  apply (dpl_comp' (fun t => - (c * exp (4 * t))) exp x).
  - apply dpl_opp, dpl_scal, dpl_expc.
  - apply derivable_pt_lim_exp.
Qed.

Definition phi' (n : nat) (t : R) : R :=
  let c1 := 2 * PI ^ 2 * INR n ^ 4 in
  let c2 := 3 * PI * INR n ^ 2 in
  let c3 := PI * INR n ^ 2 in
  (c1 * (9 * exp (9 * t)) - c2 * (5 * exp (5 * t))) * exp (- (c3 * exp (4 * t)))
  + (c1 * exp (9 * t) - c2 * exp (5 * t))
    * (exp (- (c3 * exp (4 * t))) * - (c3 * (4 * exp (4 * t)))).

Lemma phi_deriv n x : derivable_pt_lim (phi n) x (phi' n x).
Proof.
  unfold phi, phi'.
  set (c1 := 2 * PI ^ 2 * INR n ^ 4). set (c2 := 3 * PI * INR n ^ 2).
  set (c3 := PI * INR n ^ 2).
  apply (dpl_ext (fun t => (c1 * exp (9 * t) - c2 * exp (5 * t)) * exp (- (c3 * exp (4 * t)))) _ _
    ((c1 * (9 * exp (9 * x)) - c2 * (5 * exp (5 * x))) * exp (- (c3 * exp (4 * x)))
     + (c1 * exp (9 * x) - c2 * exp (5 * x))
       * (exp (- (c3 * exp (4 * x))) * - (c3 * (4 * exp (4 * x))))));
    [intros; unfold c1, c2, c3; ring|reflexivity|].
  apply (dpl_mult (fun t => c1 * exp (9 * t) - c2 * exp (5 * t)) (fun t => exp (- (c3 * exp (4 * t))))).
  - apply (dpl_minus (fun t => c1 * exp (9 * t)) (fun t => c2 * exp (5 * t)));
      apply dpl_scal, dpl_expc.
  - apply dpl_E.
Qed.

Definition Kc : R := 18 * PI ^ 2 + 15 * PI + 8 * PI ^ 3 + 12 * PI ^ 2.

Definition bn (n : nat) : R := INR n ^ 6 * exp (- (PI * INR n ^ 2)).

Lemma mono4 a b c d A B C D :
  0 <= a <= A -> 0 <= b <= B -> 0 <= c <= C -> 0 <= d <= D -> a * b * c * d <= A * B * C * D.
Proof.
  intros. apply Rmult_le_compat; [apply Rmult_le_pos; [apply Rmult_le_pos|]|..]; try lra.
  apply Rmult_le_compat; [apply Rmult_le_pos|..]; try lra.
  apply Rmult_le_compat; lra.
Qed.

(* match on a syntactic product: plain `apply Rmult_le_pos` unfolds PI = 2 * PI2 *)
Local Ltac pos :=
  repeat (match goal with |- 0 <= _ * _ => apply Rmult_le_pos end);
  try lra; try (apply pow_le; lra).

Lemma phi_deriv_bound n t Y :
  (1 <= n)%nat -> 0 <= t <= Y -> Rabs (phi' n t) <= Kc * exp (13 * Y) * bn n.
Proof.
  intros Hn Ht. unfold phi', bn, Kc. cbv zeta.
  pose proof PI_gt_3 as Hpi.
  set (x := INR n). assert (Hx : 1 <= x) by (unfold x; apply (le_INR 1); exact Hn).
  set (e4 := exp (4 * t)). set (e5 := exp (5 * t)). set (e9 := exp (9 * t)).
  set (E := exp (- (PI * x ^ 2 * e4))). set (EY := exp (13 * Y)).
  set (En := exp (- (PI * x ^ 2))).
  assert (He4 : 1 <= e4) by (unfold e4; rewrite <- exp_0; apply exp_le_mono; lra).
  assert (He5 : 0 < e5) by apply exp_pos. assert (He9 : 0 < e9) by apply exp_pos.
  assert (HE : 0 < E) by apply exp_pos. assert (HEn : 0 < En) by apply exp_pos.
  assert (HEle : E <= En).
  { unfold E, En. apply exp_le_mono. assert (0 <= PI * x ^ 2) by (apply Rmult_le_pos; nra). nra. }
  assert (H9 : e9 <= EY) by (unfold e9, EY; apply exp_le_mono; lra).
  assert (H5 : e5 <= EY) by (unfold e5, EY; apply exp_le_mono; lra).
  assert (H49 : e4 * e9 <= EY) by (unfold e4, e9, EY; rewrite <- exp_plus; apply exp_le_mono; lra).
  assert (H45 : e4 * e5 <= EY) by (unfold e4, e5, EY; rewrite <- exp_plus; apply exp_le_mono; lra).
  assert (X2 : 1 <= x ^ 2) by nra.
  assert (X4 : x ^ 2 <= x ^ 4) by (replace (x ^ 4) with (x ^ 2 * x ^ 2) by ring; nra).
  assert (X6 : x ^ 4 <= x ^ 6) by (replace (x ^ 6) with (x ^ 4 * x ^ 2) by ring; nra).
  assert (P2 : 0 < PI ^ 2) by (apply pow_lt; lra).
  assert (P3 : 0 < PI ^ 3) by (apply pow_lt; lra).
  (* the four pieces, after factoring E out *)
  set (T1 := 2 * PI ^ 2 * x ^ 4 * (9 * e9)).
  set (T2 := 3 * PI * x ^ 2 * (5 * e5)).
  set (T3 := PI * x ^ 2 * (4 * e4) * (2 * PI ^ 2 * x ^ 4 * e9)).
  set (T4 := PI * x ^ 2 * (4 * e4) * (3 * PI * x ^ 2 * e5)).
  match goal with |- Rabs ?L <= _ =>
    replace L with (E * ((T1 - T2) - (T3 - T4)))
      by (unfold T1, T2, T3, T4, E, e4, e5, e9, x; ring) end.
  rewrite Rabs_mult, (Rabs_right E) by lra.
  assert (B1 : T1 <= 18 * PI ^ 2 * x ^ 6 * EY).
  { unfold T1. replace (2 * PI ^ 2 * x ^ 4 * (9 * e9)) with (18 * PI ^ 2 * x ^ 4 * e9) by ring.
    apply Rmult_le_compat; [nra|lra|apply Rmult_le_compat_l; nra|lra]. }
  assert (B2 : T2 <= 15 * PI * x ^ 6 * EY).
  { unfold T2. replace (3 * PI * x ^ 2 * (5 * e5)) with (15 * PI * x ^ 2 * e5) by ring.
    apply Rmult_le_compat; [nra|lra|apply Rmult_le_compat_l; nra|lra]. }
  assert (B3 : T3 <= 8 * PI ^ 3 * x ^ 6 * EY).
  { unfold T3. replace (PI * x ^ 2 * (4 * e4) * (2 * PI ^ 2 * x ^ 4 * e9))
      with (8 * PI ^ 3 * (x ^ 2 * x ^ 4) * (e4 * e9)) by ring.
    replace (x ^ 2 * x ^ 4) with (x ^ 6) by ring.
    apply Rmult_le_compat_l; [nra|lra]. }
  assert (B4 : T4 <= 12 * PI ^ 2 * x ^ 6 * EY).
  { unfold T4. replace (PI * x ^ 2 * (4 * e4) * (3 * PI * x ^ 2 * e5))
      with (12 * PI ^ 2 * (x ^ 2 * x ^ 2) * (e4 * e5)) by ring.
    replace (x ^ 2 * x ^ 2) with (x ^ 4) by ring.
    apply Rmult_le_compat; [nra|nra|apply Rmult_le_compat_l; nra|lra]. }
  assert (P1 : 0 <= T1) by (unfold T1; pos). assert (P2' : 0 <= T2) by (unfold T2; pos).
  assert (P3' : 0 <= T3) by (unfold T3; pos).
  assert (P4 : 0 <= T4) by (unfold T4; pos).
  assert (Habs : Rabs ((T1 - T2) - (T3 - T4)) <= (18 * PI ^ 2 + 15 * PI + 8 * PI ^ 3 + 12 * PI ^ 2) * x ^ 6 * EY)
    by (apply abs_le_intro; lra).
  assert (0 <= (18 * PI ^ 2 + 15 * PI + 8 * PI ^ 3 + 12 * PI ^ 2) * x ^ 6 * EY).
  { pose proof (exp_pos (13 * Y)). apply Rmult_le_pos; [apply Rmult_le_pos|]; nra. }
  replace ((18 * PI ^ 2 + 15 * PI + 8 * PI ^ 3 + 12 * PI ^ 2) * EY * (x ^ 6 * En))
    with (En * ((18 * PI ^ 2 + 15 * PI + 8 * PI ^ 3 + 12 * PI ^ 2) * x ^ 6 * EY)) by ring.
  apply Rmult_le_compat; [lra|apply Rabs_pos|exact HEle|exact Habs].
Qed.

Lemma phi_lip n Y : (1 <= n)%nat -> Lip (phi n) 0 Y (Kc * exp (13 * Y) * bn n).
Proof.
  intros Hn. apply (Lip_of_deriv _ (phi' n)).
  - intros z _. apply phi_deriv.
  - intros z Hz. apply phi_deriv_bound; [exact Hn|lra].
Qed.

(* ------------------------------------------------------------------ *)
(* 3. Phi is Lipschitz on [0, Y].                                      *)

Lemma bn_nonneg n : 0 <= bn n.
Proof.
  unfold bn. apply Rmult_le_pos; [apply pow_le, pos_INR|left; apply exp_pos].
Qed.

Lemma bn_ratio n : (1 <= n)%nat -> bn (S n) <= / 2 * bn n.
Proof.
  intros Hn. unfold bn. rewrite S_INR.
  set (x := INR n). assert (Hx : 1 <= x) by (unfold x; apply (le_INR 1); exact Hn).
  pose proof PI_gt_3. pose proof expm3pi_le.
  set (En := exp (- (PI * x ^ 2))).
  assert (Hs : exp (- (PI * (x + 1) ^ 2)) = En * exp (- (PI * (2 * x + 1)))).
  { unfold En. rewrite <- exp_plus. f_equal. ring. }
  assert (Hd : exp (- (PI * (2 * x + 1))) <= / 172).
  { eapply Rle_trans; [|exact H0]. apply exp_le_mono. nra. }
  assert (Hp : (x + 1) ^ 6 <= 64 * x ^ 6).
  { replace (64 * x ^ 6) with ((2 * x) ^ 6) by ring. apply pow_le_mono; lra. }
  rewrite Hs. pose proof (exp_pos (- (PI * (2 * x + 1)))).
  assert (HEn : 0 < En) by apply exp_pos. assert (0 <= x ^ 6) by (apply pow_le; lra).
  set (D := exp (- (PI * (2 * x + 1)))) in *.
  replace ((x + 1) ^ 6 * (En * D)) with (En * ((x + 1) ^ 6 * D)) by ring.
  replace (/ 2 * (x ^ 6 * En)) with (En * (/ 2 * x ^ 6)) by ring.
  apply Rmult_le_compat_l; [lra|].
  apply (Rle_trans _ (64 * x ^ 6 * / 172)); [apply Rmult_le_compat; nra|lra].
Qed.

Lemma bn_sum N : psum bn N <= 2.
Proof.
  pose proof (geo_tail bn (/ 2) 0 N ltac:(lra)
                (fun n Hn => conj (bn_nonneg n) (bn_ratio n Hn))) as G.
  rewrite Nat.add_0_r in G. simpl psum in G. pose proof (bn_nonneg (S N)).
  assert (B1 : bn 1 <= 1).
  { unfold bn. change (INR 1) with 1. rewrite !pow1, Rmult_1_l.
    apply exp_le_1. pose proof PI_gt_3. lra. }
  assert (0 <= bn (S N) / (1 - / 2)) by (unfold Rdiv; apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]).
  replace (bn 1 / (1 - / 2)) with (2 * bn 1) in G by (field; lra). lra.
Qed.

Definition LPhi (Y : R) : R := 2 * (Kc * exp (13 * Y)).

Lemma Kc_pos : 0 < Kc.
Proof.
  unfold Kc. pose proof PI_gt_3. assert (0 < PI ^ 2) by (apply pow_lt; lra).
  assert (0 < PI ^ 3) by (apply pow_lt; lra). lra.
Qed.

Lemma psum_lip x y Y N :
  0 <= x <= Y -> 0 <= y <= Y ->
  Rabs (psum (fun n => phi n x) N - psum (fun n => phi n y) N)
  <= Kc * exp (13 * Y) * psum bn N * Rabs (x - y).
Proof.
  intros Hx Hy. induction N as [|N IH]; simpl.
  - replace (0 - 0) with 0 by ring. rewrite Rabs_R0. lra.
  - replace (psum (fun n => phi n x) N + phi (S N) x - (psum (fun n => phi n y) N + phi (S N) y))
      with ((psum (fun n => phi n x) N - psum (fun n => phi n y) N) + (phi (S N) x - phi (S N) y)) by ring.
    eapply Rle_trans; [apply Rabs_triang|].
    pose proof (phi_lip (S N) Y ltac:(lia) x y Hx Hy). lra.
Qed.

Theorem Phi_lip Y : 0 <= Y -> Lip Phi 0 Y (LPhi Y).
Proof.
  intros HY x y Hx Hy. unfold LPhi.
  set (B := 2 * (Kc * exp (13 * Y)) * Rabs (x - y)).
  pose proof (CV_minus _ _ _ _ (Phi_cv x (proj1 Hx)) (Phi_cv y (proj1 Hy))) as Hcv.
  assert (Hb : forall N, Rabs (psum (fun n => phi n x) N - psum (fun n => phi n y) N) <= B).
  { intros N. eapply Rle_trans; [apply (psum_lip x y Y N Hx Hy)|]. unfold B.
    pose proof (bn_sum N). pose proof Kc_pos. pose proof (exp_pos (13 * Y)).
    pose proof (Rabs_pos (x - y)).
    apply Rmult_le_compat_r; [lra|].
    replace (2 * (Kc * exp (13 * Y))) with (Kc * exp (13 * Y) * 2) by ring.
    apply Rmult_le_compat_l; [apply Rmult_le_pos; lra|exact H]. }
  apply abs_le_intro.
  - set (D := fun i => psum (fun n => phi n x) i - psum (fun n => phi n y) i) in *.
    assert (L : - B <= Phi x - Phi y).
    { apply (@Rle_cv_lim (fun _ => - B) D _ _); [|apply Un_cv_const|exact Hcv].
      intros N. pose proof (abs_le_elim _ _ (Hb N)). unfold D. lra. }
    lra.
  - set (D := fun i => psum (fun n => phi n x) i - psum (fun n => phi n y) i) in *.
    apply (@Rle_cv_lim D (fun _ => B) _ _); [|exact Hcv|apply Un_cv_const].
    intros N. pose proof (abs_le_elim _ _ (Hb N)). unfold D. lra.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. The moment integrands are locally integrable.                    *)

Definition gk (k : nat) (t : R) : R := t ^ (2 * k) * Phi (Rabs t).

Lemma pow_lip k R : 1 <= R -> Lip (fun t => t ^ k) (- 1) R (INR k * R ^ (pred k)).
Proof.
  intros HR. apply (Lip_of_deriv _ (fun t => INR k * t ^ pred k)).
  - intros z _. apply derivable_pt_lim_pow.
  - intros z Hz. rewrite Rabs_mult, (Rabs_right (INR k)) by (apply Rle_ge, pos_INR).
    apply Rmult_le_compat_l; [apply pos_INR|]. rewrite <- RPow_abs.
    apply pow_le_mono; [apply Rabs_pos|]. apply abs_le_intro; lra.
Qed.

Lemma gk_lip k R : 1 <= R ->
  Lip (gk k) (- 1) R (R ^ (2 * k) * LPhi R + Cphi * exp (9 * R) * (INR (2 * k) * R ^ pred (2 * k))).
Proof.
  intros HR x y Hx Hy. unfold gk.
  set (u := fun t => t ^ (2 * k)). set (v := fun t => Phi (Rabs t)).
  change (Rabs (u x * v x - u y * v y) <=
          (R ^ (2 * k) * LPhi R + Cphi * exp (9 * R) * (INR (2 * k) * R ^ pred (2 * k))) * Rabs (x - y)).
  assert (Hu : forall t, - 1 <= t <= R -> Rabs (u t) <= R ^ (2 * k)).
  { intros t Ht. unfold u. rewrite <- RPow_abs. apply pow_le_mono; [apply Rabs_pos|].
    apply abs_le_intro; lra. }
  assert (Hv : forall t, - 1 <= t <= R -> Rabs (v t) <= Cphi * exp (9 * R)).
  { intros t Ht. unfold v. pose proof (Phi_majorant (Rabs t) (Rabs_pos t)) as HM.
    eapply Rle_trans; [exact HM|]. pose proof Cphi_pos.
    assert (Ha : Rabs t <= R) by (apply abs_le_intro; lra).
    apply Rmult_le_compat_l; [lra|].
    rewrite <- (Rmult_1_r (exp (9 * R))).
    pose proof (exp_pos (9 * Rabs t)).
    apply Rmult_le_compat; [lra|left; apply exp_pos|apply exp_le_mono; lra|].
    apply exp_le_1. pose proof PI_gt_3. pose proof (exp_pos (4 * Rabs t)).
    assert (0 <= PI * exp (4 * Rabs t)) by (apply Rmult_le_pos; lra). lra. }
  assert (Lv : Rabs (v x - v y) <= LPhi R * Rabs (x - y)).
  { unfold v. eapply Rle_trans.
    - apply (Phi_lip R ltac:(lra)); split; try apply Rabs_pos; apply abs_le_intro; lra.
    - apply Rmult_le_compat_l; [unfold LPhi; pose proof Kc_pos; pose proof (exp_pos (13 * R)); nra|].
      apply Rabs_triang_inv2. }
  assert (Lu : Rabs (u x - u y) <= INR (2 * k) * R ^ pred (2 * k) * Rabs (x - y))
    by (apply (pow_lip (2 * k) R HR); assumption).
  replace (u x * v x - u y * v y) with (u x * (v x - v y) + v y * (u x - u y)) by ring.
  eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult.
  pose proof (Hu x Hx). pose proof (Hv y Hy).
  pose proof (Rabs_pos (u x)). pose proof (Rabs_pos (v y)).
  pose proof (Rabs_pos (v x - v y)). pose proof (Rabs_pos (u x - u y)).
  rewrite Rmult_plus_distr_r.
  apply Rplus_le_compat.
  - replace (R ^ (2 * k) * LPhi R * Rabs (x - y)) with (R ^ (2 * k) * (LPhi R * Rabs (x - y))) by ring.
    apply Rmult_le_compat; [apply Rabs_pos|apply Rabs_pos|apply Hu, Hx|exact Lv].
  - replace (Cphi * exp (9 * R) * (INR (2 * k) * R ^ pred (2 * k)) * Rabs (x - y))
      with (Cphi * exp (9 * R) * (INR (2 * k) * R ^ pred (2 * k) * Rabs (x - y))) by ring.
    apply Rmult_le_compat; [apply Rabs_pos|apply Rabs_pos|apply Hv, Hy|exact Lu].
Qed.

Theorem moment_RInt k a b :
  0 <= a -> a <= b -> exists I, RInt (fun t => t ^ (2 * k) * Phi t) a b I.
Proof.
  intros Ha Hab.
  set (R := b + 1).
  assert (HL : 0 <= R ^ (2 * k) * LPhi R + Cphi * exp (9 * R) * (INR (2 * k) * R ^ pred (2 * k))).
  { pose proof Cphi_pos. pose proof Kc_pos. pose proof (exp_pos (9 * R)). pose proof (exp_pos (13 * R)).
    assert (0 <= R ^ (2 * k)) by (apply pow_le; unfold R; lra).
    assert (0 <= R ^ pred (2 * k)) by (apply pow_le; unfold R; lra).
    pose proof (pos_INR (2 * k)). unfold LPhi.
    apply Rplus_le_le_0_compat; apply Rmult_le_pos; try apply Rmult_le_pos; nra. }
  destruct (RInt_of_Lip (gk k) (- 1) R _ a b HL (gk_lip k R ltac:(unfold R; lra))
              ltac:(lra) Hab ltac:(unfold R; lra)) as [I HI].
  exists I. apply (RInt_ext (gk k)); [|exact HI].
  intros x Hx. unfold gk. rewrite Rabs_right by lra. reflexivity.
Qed.

Print Assumptions RInt_of_Lip.
Print Assumptions Phi_lip.
Print Assumptions moment_RInt.
