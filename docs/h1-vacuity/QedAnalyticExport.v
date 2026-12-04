(* QedAnalyticExport.v -- qedanalytic rung A6: the moments exist, have
   certified rational boxes, and give certified boxes for the Jensen
   coefficients.

   Layer `qedanalytic` of the qed chain
       qedinterval -> qedpoly -> qedroots -> qedanalytic -> qedjensen.

   1. Decay: for t >= 1, |t^(2k) Phi(t)| <= K_k exp(-lam_k (t - 1)),
      lam_k = 4 pi e^4 - 9 - 2k > 0 for k <= 100        (`fk_decay`, `lam1_pos`).
   2. Existence: J_n = int_0^(n+1) t^(2k) Phi, as an explicit value (LipIntFTC's
      antiderivative), is Cauchy; its limit `mom k` satisfies
        RIntInf (t^(2k) Phi) 0 (mom k)                      (`mom_RIntInf`)
      and |int_0^T - mom k| <= (K_k / lam_k) e^(-lam_k (T-1)) for T >= 1.
   3. Moment boxes: the A5b finite box for int_0^1, widened by a rational
      bound tailQ k >= K_k / lam_k                            (`mom_box`).
   4. Export: A0's `imap` with the rational weights
        w(d,n,j) = C(d,j) (n+j)! / (2(n+j))!
      gives `in_box` for the Jensen coefficients OF H0, NOT OF Xi:
        JcoefH0 d n j = w(d,n,j) * mom (n+j)                    (`jensen_in_box`).
      H0(x) = int_0^oo Phi(t) cos(xt) dt = Xi(x/2)/8, so the corresponding
      Jensen coefficients of Xi(t) = xi(1/2 + it) are 8 * 4^(n+j) times
      larger.  The factor c * r^(n+j) does not change hyperbolicity of
      J^{d,n}, but these numbers are H0's, not Xi's.

   Normalisation (recorded in the hunt ticket): with Phi as defined here,
   int_0^oo Phi(t) cos(xt) dt = Xi(x/2)/8, so mom k / (2k)! are the
   coefficients of that function in -x^2; relating them to Xi is qedjensen's
   named input, not proved here.

   Probe lane (docs/h1-vacuity/); not in _CoqProject.full.

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted; not yet human-reviewed.
     Assisted-by: Claude
*)
From Stdlib Require Import Reals QArith Qreals Lra Lia List Compare_dec ZArith.
From NTS.Proofs Require Import ExpSeriesClean TaggedIntegral TaggedIntegralChange LipInt LipIntFTC
  QedPoly QedInterval.
From QedProbe Require Import QedAnalyticExp.
From QedProbe Require Import QedAnalyticTail QedAnalyticPhi QedAnalyticLocalInt QedAnalyticMoment
  QedAnalyticBoxMap.
From QedProbe Require QedAnalyticPi.
Import ListNotations.

Local Open Scope R_scope.

(* ------------------------------------------------------------------ *)
(* 1. Decay on [1, oo).                                                *)

Definition Kk (k : nat) : R := Cphi * term k 9 PI 1.
Definition lam1 (k : nat) : R := lam_of k 9 PI 1.

Lemma term_nonneg k j a t : 0 <= t -> 0 <= term k j a t.
Proof.
  intros Ht. unfold term. apply Rmult_le_pos; [apply Rmult_le_pos|];
    [apply pow_le; lra|left; apply exp_pos|left; apply exp_pos].
Qed.

Lemma Kk_nonneg k : 0 <= Kk k.
Proof. unfold Kk. pose proof Cphi_pos. pose proof (term_nonneg k 9 PI 1 ltac:(lra)). nra. Qed.

Lemma fk_decay k t : 1 <= t -> Rabs (fk k t) <= Kk k * exp ((- lam1 k) * (t - 1)).
Proof.
  intros Ht. unfold fk, Kk, lam1. pose proof PI_gt_3.
  rewrite Rabs_mult, (Rabs_right (t ^ (2 * k))) by (apply Rle_ge, pow_le; lra).
  pose proof (Phi_majorant t ltac:(lra)) as HM.
  pose proof (pow_le t (2 * k) ltac:(lra)).
  pose proof (term_majorant k 9 PI 1 t ltac:(lra) Ht ltac:(lra) ltac:(lra)) as HT.
  pose proof Cphi_pos.
  apply (Rle_trans _ (t ^ (2 * k) * (Cphi * (exp (9 * t) * exp (- (PI * exp (4 * t))))))).
  - apply Rmult_le_compat_l; assumption.
  - replace (t ^ (2 * k) * (Cphi * (exp (9 * t) * exp (- (PI * exp (4 * t))))))
      with (Cphi * term k 9 PI t) by (unfold term; ring).
    rewrite Rmult_assoc. apply Rmult_le_compat_l; lra.
Qed.

Lemma exp4_ge : 33 <= exp 4.
Proof.
  pose proof (E1_le_exp 4 4 ltac:(lra)) as H. unfold E1 in H. simpl in H.
  match type of H with ?L <= _ => assert (L >= 33) by (field_simplify; lra) end. lra.
Qed.

Lemma lam1_pos k : (k <= 100)%nat -> 0 < lam1 k.
Proof.
  intros Hk. unfold lam1, lam_of. pose proof PI_gt_3. pose proof exp4_ge.
  rewrite Rmult_1_r, Rdiv_1_r.
  assert (INR (2 * k) <= 200) by (replace 200 with (INR 200) by (simpl; ring); apply le_INR; lia).
  nra.
Qed.

Lemma seg_bound k a b I :
  (k <= 100)%nat -> 1 <= a -> a <= b -> RInt (fk k) a b I ->
  Rabs I <= Kk k / lam1 k * exp ((- lam1 k) * (a - 1)).
Proof.
  intros Hk Ha Hab HI.
  pose proof (lam1_pos k Hk) as Hl. pose proof (Kk_nonneg k) as HK.
  set (K' := Kk k * exp ((- lam1 k) * (a - 1))).
  assert (HK' : 0 <= K') by (unfold K'; pose proof (exp_pos ((- lam1 k) * (a - 1))); nra).
  pose proof (RInt_exp_decay K' (lam1 k) a b Hl HK' Hab) as HG.
  assert (Hdom : forall t, a <= t <= b -> Rabs (fk k t) <= K' * exp ((- lam1 k) * (t - a))).
  { intros t Ht. eapply Rle_trans; [apply fk_decay; lra|]. unfold K'.
    rewrite Rmult_assoc, <- exp_plus. right. f_equal. f_equal. ring. }
  pose proof (exp_pos ((- lam1 k) * (b - a))).
  assert (HB : K' / lam1 k * (1 - exp ((- lam1 k) * (b - a))) <= K' / lam1 k).
  { assert (0 <= K' / lam1 k) by (unfold Rdiv; apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]).
    nra. }
  replace (Kk k / lam1 k * exp ((- lam1 k) * (a - 1))) with (K' / lam1 k) by (unfold K'; field; lra).
  apply abs_le_intro.
  - pose proof (RInt_le (fun t => - fk k t) _ a b (- I) _ (RInt_opp _ _ _ _ HI) HG) as Hm.
    assert (- I <= K' / lam1 k * (1 - exp ((- lam1 k) * (b - a)))).
    { apply Hm. intros x Hx. pose proof (abs_le_elim _ _ (Hdom x Hx)). lra. }
    lra.
  - pose proof (RInt_le (fk k) _ a b I _ HI HG) as Hp.
    assert (I <= K' / lam1 k * (1 - exp ((- lam1 k) * (b - a)))).
    { apply Hp. intros x Hx. pose proof (abs_le_elim _ _ (Hdom x Hx)). lra. }
    lra.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. Existence of the moments.                                        *)

Definition Lk (k : nat) (W : R) : R :=
  W ^ (2 * k) * LPhi W + Cphi * exp (9 * W) * (INR (2 * k) * W ^ pred (2 * k)).

Lemma Lk_nonneg k W : 1 <= W -> 0 <= Lk k W.
Proof.
  intros HR. unfold Lk, LPhi.
  pose proof Cphi_pos. pose proof Kc_pos. pose proof (exp_pos (9 * W)). pose proof (exp_pos (13 * W)).
  assert (0 <= W ^ (2 * k)) by (apply pow_le; lra).
  assert (0 <= W ^ pred (2 * k)) by (apply pow_le; lra).
  pose proof (pos_INR (2 * k)).
  apply Rplus_le_le_0_compat; apply Rmult_le_pos; try apply Rmult_le_pos; nra.
Qed.

(* explicit antiderivative of gk on (-1, W) *)
Definition Fk (k : nat) (W : R) (HR : 1 <= W) : R -> R :=
  lipF (gk k) (- 1) W (Lk k W) (Lk_nonneg k W HR) (gk_lip k W HR).

Lemma RInt_Fk k W HR a b :
  - 1 < a -> a <= b -> b < W -> RInt (gk k) a b (Fk k W HR b - Fk k W HR a).
Proof.
  intros Ha Hab Hb. unfold Fk.
  apply (tagged_ftc_lip _ (gk k) a b (Lk k W) Hab).
  - intros x Hx. apply lip_ftc. lra.
  - intros x y Hx Hy. apply (gk_lip k W HR); lra.
Qed.

Lemma HRn (n : nat) : 1 <= INR n + 2.
Proof. pose proof (pos_INR n). lra. Qed.

Definition Jn (k n : nat) : R := Fk k (INR n + 2) (HRn n) (INR n + 1) - Fk k (INR n + 2) (HRn n) 0.

Lemma Jn_RInt k n : RInt (fk k) 0 (INR n + 1) (Jn k n).
Proof.
  pose proof (pos_INR n).
  apply (RInt_ext (gk k)); [|apply RInt_Fk; lra].
  intros x Hx. unfold gk, fk. rewrite Rabs_right by lra. reflexivity.
Qed.

(* splitting a known integral at an interior point *)
Lemma RInt_split_unique k a b c I J :
  0 <= a -> a <= b -> b <= c -> RInt (fk k) a c I -> RInt (fk k) a b J ->
  exists I2, RInt (fk k) b c I2 /\ I = J + I2.
Proof.
  intros Ha Hab Hbc HI HJ.
  destruct (moment_RInt k b c ltac:(lra) Hbc) as [I2 H2].
  destruct (RInt_bounded _ _ _ _ HI) as [M HM].
  exists I2. split; [exact H2|].
  apply (RInt_unique (fk k) a c); [exact HI|].
  apply (RInt_chasles (fk k) a b c M); assumption.
Qed.

Definition Bk (k : nat) : R := Kk k / lam1 k.

Lemma Bk_nonneg k : (k <= 100)%nat -> 0 <= Bk k.
Proof.
  intros Hk. unfold Bk. pose proof (lam1_pos k Hk). pose proof (Kk_nonneg k).
  unfold Rdiv. apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra].
Qed.

Lemma Jn_diff k n m :
  (k <= 100)%nat -> (n <= m)%nat ->
  Rabs (Jn k m - Jn k n) <= Bk k * exp (- lam1 k) ^ n.
Proof.
  intros Hk Hnm.
  pose proof (pos_INR n). assert (INR n <= INR m) by (apply le_INR; lia).
  destruct (RInt_split_unique k 0 (INR n + 1) (INR m + 1) (Jn k m) (Jn k n)
              ltac:(lra) ltac:(lra) ltac:(lra) (Jn_RInt k m) (Jn_RInt k n)) as [I2 [H2 E]].
  replace (Jn k m - Jn k n) with I2 by lra.
  eapply Rle_trans; [apply (seg_bound k (INR n + 1) (INR m + 1) I2 Hk ltac:(lra) ltac:(lra) H2)|].
  unfold Bk. rewrite <- exp_INR_mult. right. f_equal. f_equal. ring.
Qed.

Lemma Jn_cauchy k : (k <= 100)%nat -> Cauchy_crit (Jn k).
Proof.
  intros Hk eps He.
  pose proof (lam1_pos k Hk) as Hl. pose proof (Bk_nonneg k Hk) as HB.
  set (q := exp (- lam1 k)).
  assert (Hq : 0 < q < 1).
  { unfold q. split; [apply exp_pos|]. rewrite <- exp_0. apply exp_lt_mono. lra. }
  destruct (pow_lt_1_zero q ltac:(rewrite Rabs_right; lra) (eps / (Bk k + 1))
              ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN].
  exists N. intros n m Hn Hm. unfold R_dist.
  assert (Hsmall : forall p, (N <= p)%nat -> Bk k * q ^ p < eps).
  { intros p Hp. specialize (HN p Hp). rewrite Rabs_right in HN by (apply Rle_ge, pow_le; lra).
    pose proof (pow_le q p ltac:(lra)).
    apply (Rle_lt_trans _ (Bk k * (eps / (Bk k + 1)))); [apply Rmult_le_compat_l; lra|].
    unfold Rdiv. assert (Bk k * / (Bk k + 1) < 1).
    { apply (Rmult_lt_reg_r (Bk k + 1)); [lra|]. rewrite Rmult_assoc, Rinv_l by lra. lra. }
    assert (0 < eps) by lra. nra. }
  destruct (Nat.le_ge_cases n m) as [Hnm|Hmn].
  - rewrite Rabs_minus_sym. eapply Rle_lt_trans; [apply Jn_diff; assumption|]. apply Hsmall, Hn.
  - eapply Rle_lt_trans; [apply Jn_diff; assumption|]. apply Hsmall, Hm.
Qed.

(* THE MOMENTS (k <= 100; 0 otherwise). *)
Definition mom (k : nat) : R :=
  match le_lt_dec k 100 with
  | left H => proj1_sig (R_complete _ (Jn_cauchy k H))
  | right _ => 0
  end.

Lemma mom_cv k : (k <= 100)%nat -> Un_cv (Jn k) (mom k).
Proof.
  intros Hk. unfold mom. destruct (le_lt_dec k 100) as [H|H]; [|lia].
  apply (proj2_sig (R_complete _ (Jn_cauchy k H))).
Qed.

Lemma nat_above (T : R) : exists N : nat, T <= INR N.
Proof.
  destruct (archimed (Rabs T)) as [H _].
  assert (0 <= IZR (up (Rabs T))) by (pose proof (Rabs_pos T); lra).
  exists (Z.to_nat (up (Rabs T))).
  rewrite INR_IZR_INZ, Z2Nat.id by (apply le_IZR; lra).
  pose proof (Rle_abs T). lra.
Qed.

Theorem mom_near k T J :
  (k <= 100)%nat -> 1 <= T -> RInt (fk k) 0 T J ->
  Rabs (J - mom k) <= Bk k * exp ((- lam1 k) * (T - 1)).
Proof.
  intros Hk HT HJ.
  set (B := Bk k * exp ((- lam1 k) * (T - 1))).
  destruct (nat_above T) as [N0 HN0].
  assert (Hb : forall j, Rabs (Jn k (j + N0) - J) <= B).
  { intros j. pose proof (pos_INR j). pose proof (pos_INR N0).
    destruct (RInt_split_unique k 0 T (INR j + INR N0 + 1) (Jn k (j + N0)) J
                ltac:(lra) ltac:(lra) ltac:(lra) ltac:(pose proof (Jn_RInt k (j + N0)) as Hx;
                                              rewrite plus_INR in Hx; exact Hx) HJ) as [I2 [H2 E]].
    replace (Jn k (j + N0) - J) with I2 by lra.
    apply (seg_bound k T (INR j + INR N0 + 1) I2 Hk HT ltac:(lra) H2). }
  pose proof (Un_cv_shift (Jn k) (mom k) N0 (mom_cv k Hk)) as Hcv.
  apply abs_le_intro.
  - assert (L : mom k <= J + B).
    { apply (@Rle_cv_lim (fun j => Jn k (j + N0)) (fun _ => J + B) _ _); [|exact Hcv|apply Un_cv_const].
      intros j. pose proof (abs_le_elim _ _ (Hb j)). lra. }
    lra.
  - assert (L : J - B <= mom k).
    { apply (@Rle_cv_lim (fun _ => J - B) (fun j => Jn k (j + N0)) _ _); [|apply Un_cv_const|exact Hcv].
      intros j. pose proof (abs_le_elim _ _ (Hb j)). lra. }
    lra.
Qed.

(* A6 HEADLINE 1: the improper moment integrals exist. *)
Theorem mom_RIntInf k : (k <= 100)%nat -> RIntInf (fk k) 0 (mom k).
Proof.
  intros Hk eps He.
  pose proof (lam1_pos k Hk) as Hl. pose proof (Bk_nonneg k Hk) as HB.
  set (T0 := 1 + Bk k / (lam1 k * eps) + 1).
  assert (HT0 : 0 < Bk k / (lam1 k * eps) + 1).
  { assert (0 <= Bk k / (lam1 k * eps)).
    { unfold Rdiv. apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; nra]. } lra. }
  exists T0. split; [unfold T0; lra|]. intros T HT.
  destruct (moment_RInt k 0 T ltac:(lra) ltac:(unfold T0 in HT; lra)) as [J HJ].
  exists J. split; [exact HJ|].
  eapply Rle_lt_trans; [apply (mom_near k T J Hk ltac:(unfold T0 in HT; lra) HJ)|].
  set (s := lam1 k * (T - 1)).
  assert (Hs : Bk k / eps < s).
  { unfold s. assert (T - 1 >= Bk k / (lam1 k * eps) + 1) by (unfold T0 in HT; lra).
    replace (Bk k / eps) with (lam1 k * (Bk k / (lam1 k * eps))) by (field; lra).
    nra. }
  replace ((- lam1 k) * (T - 1)) with (- s) by (unfold s; ring).
  rewrite exp_Ropp. pose proof (exp_ge_1_plus s ltac:(unfold s in *;
    assert (0 <= Bk k / eps) by (unfold Rdiv; apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]); lra)).
  pose proof (exp_pos s).
  apply (Rmult_lt_reg_r (exp s)); [lra|]. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  assert (Bk k < eps * s).
  { apply (Rmult_lt_reg_r (/ eps)); [apply Rinv_0_lt_compat; lra|].
    replace (eps * s * / eps) with s by (field; lra). exact Hs. }
  nra.
Qed.


(* ------------------------------------------------------------------ *)
(* 3. Moment boxes.                                                    *)

Local Open Scope Q_scope.
Definition tailQ (k : nat) : Q :=
  33 * e9_hi * dexp_hi / (4 * pi_lo * e4_lo - 9 - 2 * inject_Z (Z.of_nat k)).
Local Open Scope R_scope.

Lemma exp_facts :
  Q2R e4_lo <= exp 4 /\ exp 9 <= Q2R e9_hi /\ exp (- (PI * exp 4)) <= Q2R dexp_hi.
Proof.
  pose proof QedAnalyticPi.PI_encl as [Hpl _].
  pose proof (exp_check_sound 4 12 6 64 e4_lo (54598150034 # 1000000000)
                ltac:(vm_compute; reflexivity)) as [He4 _].
  pose proof (exp_check_sound 9 12 8 64 (8103083 # 1000) e9_hi
                ltac:(vm_compute; reflexivity)) as [_ He9].
  pose proof (exp_check_sound (- (pi_lo * e4_lo)) 16 10 400 0 dexp_hi
                ltac:(vm_compute; reflexivity)) as [_ Hd].
  replace (Q2R 4) with 4 in He4 by (unfold Q2R; simpl; field).
  replace (Q2R 9) with 9 in He9 by (unfold Q2R; simpl; field).
  rewrite Q2R_opp, Q2R_mult in Hd.
  assert (Hp : Q2R pi_lo <= PI) by (unfold pi_lo; lra).
  assert (Hpos : 0 < Q2R pi_lo /\ 0 < Q2R e4_lo) by (unfold pi_lo, e4_lo, Q2R; simpl; split; lra).
  split; [exact He4|split; [exact He9|]].
  eapply Rle_trans; [|exact Hd]. apply exp_le_mono.
  pose proof (exp_pos 4). apply Ropp_le_contravar. apply Rmult_le_compat; lra.
Qed.

Lemma Bk_le_tailQ k : (k <= 100)%nat -> Bk k <= Q2R (tailQ k).
Proof.
  intros Hk. destruct exp_facts as [He4 [He9 Hd]].
  pose proof (lam1_pos k Hk) as Hl. pose proof Cphi_le_33. pose proof Cphi_pos.
  pose proof QedAnalyticPi.PI_encl as [Hpl _].
  assert (Hp : Q2R pi_lo <= PI) by (unfold pi_lo; lra).
  assert (Hpos : 0 < Q2R pi_lo /\ 0 < Q2R e4_lo) by (unfold pi_lo, e4_lo, Q2R; simpl; split; lra).
  assert (Hk' : INR (2 * k) = 2 * INR k) by (rewrite mult_INR; simpl; ring).
  assert (HkR : INR k <= 100) by (replace 100 with (INR 100) by (simpl; ring); apply le_INR; exact Hk).
  set (lq := Q2R (4 * pi_lo * e4_lo - 9 - 2 * inject_Z (Z.of_nat k))).
  assert (Elq : lq = 4 * Q2R pi_lo * Q2R e4_lo - 9 - 2 * INR k).
  { unfold lq. rewrite !Q2R_minus, !Q2R_mult, Q2R_inject_Z, <- INR_IZR_INZ.
    replace (Q2R 4) with 4 by (unfold Q2R; simpl; field).
    replace (Q2R 9) with 9 by (unfold Q2R; simpl; field).
    replace (Q2R 2) with 2 by (unfold Q2R; simpl; field). ring. }
  assert (Hlq : 0 < lq) by (rewrite Elq; unfold pi_lo, e4_lo, Q2R; simpl; lra).
  assert (Hlam : lq <= lam1 k).
  { rewrite Elq. unfold lam1, lam_of. rewrite Rmult_1_r, Rdiv_1_r, Hk'.
    assert (Q2R pi_lo * Q2R e4_lo <= PI * exp 4) by (apply Rmult_le_compat; lra). lra. }
  assert (Hterm : term k 9 PI 1 <= Q2R e9_hi * Q2R dexp_hi).
  { unfold term. rewrite pow1, Rmult_1_l, !Rmult_1_r.
    pose proof (exp_pos 9). pose proof (exp_pos (- (PI * exp 4))).
    apply Rmult_le_compat; lra. }
  pose proof (term_nonneg k 9 PI 1 ltac:(lra)).
  unfold Bk, Kk, tailQ. rewrite Q2R_div.
  2:{ intros Z. apply Qeq_eqR in Z. fold lq in Z. rewrite Q2R_0 in Z. lra. }
  fold lq. rewrite !Q2R_mult. replace (Q2R 33) with 33 by (unfold Q2R; simpl; field).
  unfold Rdiv. apply Rmult_le_compat.
  - apply Rmult_le_pos; lra.
  - left. apply Rinv_0_lt_compat. lra.
  - rewrite Rmult_assoc. apply Rmult_le_compat; lra.
  - apply Rinv_le_contravar; lra.
Qed.

Theorem mom_encl_box k c lo hi :
  (k <= 100)%nat -> (1 <= c)%nat -> moment_encl k c = Some (lo, hi) ->
  Q2R lo - Q2R (tailQ k) <= mom k <= Q2R hi + Q2R (tailQ k).
Proof.
  intros Hk Hc E.
  destruct (moment_RInt k 0 1 ltac:(lra) ltac:(lra)) as [I HI].
  pose proof (moment_encl_sound k c lo hi I Hc E HI) as HB.
  pose proof (mom_near k 1 I Hk ltac:(lra) HI) as Hn.
  replace ((- lam1 k) * (1 - 1)) with 0 in Hn by ring. rewrite exp_0, Rmult_1_r in Hn.
  pose proof (Bk_le_tailQ k Hk). apply abs_le_elim in Hn. lra.
Qed.

(* the box of m_0 .. m_K *)
Local Open Scope Q_scope.
Fixpoint mboxes (c : nat) (ks : list nat) : option box :=
  match ks with
  | [] => Some []
  | k :: ks' =>
      match moment_encl k c, mboxes c ks' return option box with
      | Some (lo, hi), Some b => Some ((lo - tailQ k, hi + tailQ k) :: b)
      | _, _ => None
      end
  end.
Local Open Scope R_scope.

Theorem mboxes_sound c ks b :
  (1 <= c)%nat -> Forall (fun k => (k <= 100)%nat) ks -> mboxes c ks = Some b ->
  in_box (map mom ks) b.
Proof.
  intros Hc Hks. revert b. induction Hks as [|k ks' Hk Hks' IH]; intros b E.
  - cbn [mboxes] in E. injection E as <-. constructor.
  - cbn [mboxes] in E. destruct (moment_encl k c) as [[lo hi]|] eqn:Em; [|discriminate].
    destruct (mboxes c ks') as [b'|] eqn:Eb; [|discriminate].
    injection E as <-. cbn [map]. constructor; [|exact (IH b' eq_refl)].
    cbn [fst snd]. rewrite Q2R_minus, Q2R_plus. apply (mom_encl_box k c lo hi Hk Hc Em).
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Export: Jensen coefficient boxes.                                *)

Local Open Scope Q_scope.
(* w(d,n,j) = C(d,j) (n+j)! / (2(n+j))! *)
Definition wQ (d n j : nat) : Q :=
  inject_Z (Zfact d) / (inject_Z (Zfact j) * inject_Z (Zfact (d - j)))
  * (inject_Z (Zfact (n + j)) / inject_Z (Zfact (2 * (n + j)))).

Definition jrow (d n j : nat) : list Q := repeat 0 (n + j) ++ [wQ d n j].
Definition jrows (d n : nat) : list (list Q) := map (jrow d n) (seq 0 (S d)).
Local Open Scope R_scope.

(* Jensen coefficient j of J^{d,n} for H0 = Xi(x/2)/8 (gamma_k = k! mom k / (2k)!).
   The Xi coefficient is 8 * 4^(n+j) * JcoefH0 d n j. *)
Definition JcoefH0 (d n j : nat) : R := Q2R (wQ d n j) * mom (n + j).

Lemma rdot_single i w p :
  (i < length p)%nat -> rdot (repeat 0%Q i ++ [w]) p = Q2R w * nth i p 0.
Proof.
  revert p. induction i as [|i IH]; intros p Hi; destruct p as [|c p']; simpl in *; try lia.
  - ring.
  - rewrite Q2R_0, IH by lia. ring.
Qed.

(* A6 HEADLINE 2: certified boxes for the Jensen coefficients. *)
Theorem jensen_in_box d n c b :
  (n + d <= 100)%nat -> (1 <= c)%nat -> mboxes c (seq 0 (S (n + d))) = Some b ->
  in_box (map (JcoefH0 d n) (seq 0 (S d))) (imap (jrows d n) b).
Proof.
  intros Hnd Hc E.
  assert (Hks : Forall (fun k => (k <= 100)%nat) (seq 0 (S (n + d)))).
  { apply Forall_forall. intros k Hin. apply in_seq in Hin. lia. }
  pose proof (imap_sound (jrows d n) _ _ (mboxes_sound c _ b Hc Hks E)) as H.
  replace (map (JcoefH0 d n) (seq 0 (S d))) with (rmap (jrows d n) (map mom (seq 0 (S (n + d))))).
  - exact H.
  - unfold rmap, jrows. rewrite map_map. apply map_ext_in. intros j Hj. apply in_seq in Hj.
    unfold jrow, JcoefH0. rewrite rdot_single by (rewrite length_map, length_seq; lia).
    f_equal. rewrite (nth_indep _ 0 (mom 0)) by (rewrite length_map, length_seq; lia).
    rewrite map_nth, seq_nth by lia. reflexivity.
Qed.



(* ------------------------------------------------------------------ *)
(* Instance: J^{2,0} end to end (64 cells per moment).                 *)

Definition imapf (rows : list (list Q)) (o : option box) : option box :=
  match o return option box with Some b => Some (imap rows b) | None => None end.

Definition okf (o : option box) : bool :=
  match o return bool with Some b => box_wf b | None => false end.

(* Case analysis happens on a variable `o`, never on the computed term,
   and the instance is stated on the explicit term (no wrapper constant):
   `destruct` on, or `unfold` of, a constant standing for the computation
   made the kernel convert by evaluating `mboxes` lazily at Qed (did not
   finish in 25 min). *)
Lemma okf_some (o : option box) : okf o = true -> exists b, o = Some b /\ box_wf b = true.
Proof. unfold okf. destruct o as [b|]; [intros H; now exists b|discriminate]. Qed.

Lemma imapf_some (o : option box) (rows : list (list Q)) b :
  imapf rows o = Some b -> exists b0, o = Some b0 /\ b = imap rows b0.
Proof. unfold imapf. destruct o as [b0|]; [intros H; injection H as <-; now exists b0|discriminate]. Qed.

(* The pipeline runs and the certified box is well formed.  Numerically
   (hunt ticket): c0 in [0.0374, 0.0900], c1 in [2.95e-4, 1.25e-3],
   c2 in [7.1e-7, 3.6e-6]; true values 0.0621, 7.18e-4, 1.93e-6.  The box
   admits a negative discriminant, so `box_cert` cannot accept it at this
   width (d = 2 margin is 7%). *)
Theorem J20_in_box :
  exists b, imapf (jrows 2 0) (mboxes 64 (seq 0 3)) = Some b /\ box_wf b = true /\
    in_box (map (JcoefH0 2 0) (seq 0 3)) b.
Proof.
  assert (H : okf (imapf (jrows 2 0) (mboxes 64 (seq 0 3))) = true) by (vm_compute; reflexivity).
  destruct (okf_some _ H) as [b [E Hwf]].
  exists b. split; [exact E|]. split; [exact Hwf|].
  destruct (imapf_some _ _ _ E) as [b0 [Eb ->]].
  apply (jensen_in_box 2 0 64 b0); [lia|lia|exact Eb].
Qed.

Print Assumptions mom_RIntInf.
Print Assumptions mom_encl_box.
Print Assumptions jensen_in_box.
Print Assumptions J20_in_box.
