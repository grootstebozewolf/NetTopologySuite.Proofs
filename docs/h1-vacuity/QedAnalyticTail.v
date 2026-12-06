(* QedAnalyticTail.v -- qedanalytic rung A4: tails of the moment integrals.

   Layer `qedanalytic` of the qed chain
       qedinterval -> qedpoly -> qedroots -> qedanalytic -> qedjensen.

   The moments m_k = int_0^oo t^(2k) Phi(t) dt split at T into a finite
   part (rung A5) and a tail.  Every term of Phi has the shape
       t^(2k) e^(j t) exp(-a e^(4t))      (a = pi n^2, j in {5, 9}),
   and this file bounds such tails without integrating the double
   exponential and without ln:

   1. `term_majorant`: for t >= T > 0, a, j >= 0,
        t^(2k) e^(jt) exp(-a e^(4t))
          <= [T^(2k) e^(jT) exp(-a e^(4T))] * exp(-lam (t - T)),
        lam = 4 a e^(4T) - j - 2k/T.
      (e^(4s) >= 1 + 4s and t <= T e^(s/T), s = t - T.)
   2. `tail_exp_majorant`: if the improper integral of f over [T, oo)
      exists and |f t| <= K exp(-lam (t - T)) there, lam > 0, then the
      integral has absolute value at most K / lam.  The majorant is
      integrated by the clean tagged FTC (TaggedIntegral.v).
   3. `tail_term`: 1 + 2 combined, for C * (one term).
   4. Instance `tail_instance`: T = 1, k = 2, j = 9, a = pi:
      |int_1^oo f| <= 4e-74 for any f dominated by t^4 e^(9t) exp(-pi e^(4t)).
      Uses A2 (`PI_encl`) and A1 (`exp_check_sound`).

   Existence of the improper integral (and summation over n) is NOT proved
   here: it is a hypothesis (RIntInf), discharged by A3/A6.

   Headline: `tail_exp_majorant`, `term_majorant`, `tail_term`,
   `tail_instance`.

   Probe lane (docs/h1-vacuity/); not in _CoqProject.full.
   Compile (after ExpSeriesClean, LogRpowClean, TaggedIntegral):
     rocq c -Q theories NTS.Proofs -Q docs/h1-vacuity QedProbe docs/h1-vacuity/QedAnalyticQ.v
     rocq c -Q theories NTS.Proofs -Q docs/h1-vacuity QedProbe docs/h1-vacuity/QedAnalyticExp.v
     rocq c -Q theories NTS.Proofs -Q docs/h1-vacuity QedProbe docs/h1-vacuity/QedAnalyticPi.v
     rocq c -Q theories NTS.Proofs -Q docs/h1-vacuity QedProbe docs/h1-vacuity/QedAnalyticTail.v

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted; not yet human-reviewed.
     Assisted-by: Claude
*)
From Stdlib Require Import Reals QArith Qreals Lra Lia.
From NTS.Proofs Require Import ExpSeriesClean TaggedIntegral.
From QedProbe Require QedAnalyticExp QedAnalyticPi.

Local Open Scope R_scope.

(* ------------------------------------------------------------------ *)
(* 1. Integrating the exponential majorant.                            *)

Lemma dpl_exp_aff c T x :
  derivable_pt_lim (fun t => exp (c * (t - T))) x (c * exp (c * (x - T))).
Proof.
  assert (Hin : derivable_pt_lim (fun t => c * (t - T)) x c).
  { apply (dpl_ext (fun t => c * t - c * T) _ _ (c - 0)); [intros; ring|ring|].
    apply dpl_minus; [apply dpl_lin|apply derivable_pt_lim_const]. }
  apply (dpl_ext (fun t => exp (c * (t - T))) _ _ (exp (c * (x - T)) * c));
    [reflexivity|ring|].
  apply (dpl_comp' (fun t => c * (t - T)) exp x c); [exact Hin|].
  apply derivable_pt_lim_exp.
Qed.

Lemma exp_le_1 x : x <= 0 -> exp x <= 1.
Proof. intros H. rewrite <- exp_0. apply exp_le_mono. exact H. Qed.

Lemma RInt_exp_decay K lam T X :
  0 < lam -> 0 <= K -> T <= X ->
  RInt (fun t => K * exp ((- lam) * (t - T))) T X
       (K / lam * (1 - exp ((- lam) * (X - T)))).
Proof.
  intros Hl HK HX.
  set (G := fun t => - (K / lam) * exp ((- lam) * (t - T))).
  replace (K / lam * (1 - exp ((- lam) * (X - T)))) with (G X - G T).
  2:{ unfold G. replace (T - T) with 0 by ring. rewrite Rmult_0_r, exp_0. field. lra. }
  apply (tagged_ftc_c1 G _ (fun t => K * ((- lam) * exp ((- lam) * (t - T)))) T X (lam * K) HX).
  - intros x _. unfold G.
    apply (dpl_ext (fun t => - (K / lam) * exp ((- lam) * (t - T))) _ _
                   (- (K / lam) * ((- lam) * exp ((- lam) * (x - T)))));
      [reflexivity|field; lra|].
    apply dpl_scal, dpl_exp_aff.
  - intros x _. apply dpl_scal, dpl_exp_aff.
  - intros x Hx. pose proof (exp_pos ((- lam) * (x - T))).
    assert (exp ((- lam) * (x - T)) <= 1) by (apply exp_le_1; nra).
    set (E := exp ((- lam) * (x - T))) in *.
    assert (H1 : 0 <= K * lam * E) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
    assert (H2 : K * lam * E <= K * lam * 1)
      by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
    replace (K * (- lam * E)) with (- (K * lam * E)) by ring.
    apply abs_le_intro; lra.
Qed.

(* A4 HEADLINE (generic). *)
Theorem tail_exp_majorant f T I K lam :
  0 < lam -> RIntInf f T I ->
  (forall t, T <= t -> Rabs (f t) <= K * exp ((- lam) * (t - T))) ->
  Rabs I <= K / lam.
Proof.
  intros Hl HI Hf.
  assert (HK : 0 <= K).
  { pose proof (Hf T (Rle_refl T)) as H0. replace (T - T) with 0 in H0 by ring.
    rewrite Rmult_0_r, exp_0 in H0. pose proof (Rabs_pos (f T)). lra. }
  assert (Hfin : forall X J, T <= X -> RInt f T X J -> Rabs J <= K / lam).
  { intros X J HX HJ.
    pose proof (RInt_exp_decay K lam T X Hl HK HX) as HG.
    pose proof (exp_pos ((- lam) * (X - T))).
    assert (HB : K / lam * (1 - exp ((- lam) * (X - T))) <= K / lam).
    { assert (0 <= K / lam) by (unfold Rdiv; apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]). nra. }
    apply abs_le_intro.
    - pose proof (RInt_le (fun t => - f t) _ T X (- J) _ (RInt_opp _ _ _ _ HJ) HG) as Hm.
      assert (H' : - J <= K / lam * (1 - exp ((- lam) * (X - T)))).
      { apply Hm. intros x Hx. pose proof (abs_le_elim _ _ (Hf x (proj1 Hx))). lra. }
      lra.
    - pose proof (RInt_le f _ T X J _ HJ HG) as Hp.
      assert (H' : J <= K / lam * (1 - exp ((- lam) * (X - T)))).
      { apply Hp. intros x Hx. pose proof (abs_le_elim _ _ (Hf x (proj1 Hx))). lra. }
      lra. }
  apply abs_le_intro; apply close_le; intros e He;
    destruct (HI e He) as [T0 [A0 H0]]; destruct (H0 T0 (Rle_refl _)) as [J [HJ LJ]];
    pose proof (abs_le_elim _ _ (Hfin T0 J A0 HJ)); apply abs_lt_elim in LJ; lra.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. The pointwise majorant of one term of Phi.                       *)

Definition term (k : nat) (j a t : R) : R := t ^ (2 * k) * exp (j * t) * exp (- (a * exp (4 * t))).

Definition lam_of (k : nat) (j a T : R) : R := 4 * a * exp (4 * T) - j - INR (2 * k) / T.

Theorem term_majorant k j a T t :
  0 < T -> T <= t -> 0 <= a -> 0 <= j ->
  term k j a t <= term k j a T * exp ((- lam_of k j a T) * (t - T)).
Proof.
  intros HT Ht Ha Hj. unfold term, lam_of.
  set (s := t - T). assert (Hs : 0 <= s) by (unfold s; lra).
  assert (Et : t = T + s) by (unfold s; ring). rewrite Et.
  (* power factor *)
  assert (H1 : (T + s) ^ (2 * k) <= T ^ (2 * k) * exp (INR (2 * k) * (s / T))).
  { rewrite exp_INR_mult, <- Rpow_mult_distr. apply pow_le_mono; [lra|].
    pose proof (add_one_le_exp (s / T)) as E.
    replace (T + s) with (T * (1 + s / T)) by (field; lra).
    apply Rmult_le_compat_l; lra. }
  (* e^(j t) *)
  assert (H2 : exp (j * (T + s)) = exp (j * T) * exp (j * s)).
  { rewrite <- exp_plus. f_equal. ring. }
  (* double exponential *)
  assert (H3 : exp (- (a * exp (4 * (T + s))))
               <= exp (- (a * exp (4 * T))) * exp (- (4 * a * exp (4 * T)) * s)).
  { rewrite <- exp_plus. apply exp_le_mono.
    replace (4 * (T + s)) with (4 * T + 4 * s) by ring. rewrite exp_plus.
    pose proof (add_one_le_exp (4 * s)). pose proof (exp_pos (4 * T)).
    assert (a * exp (4 * T) * (1 + 4 * s) <= a * exp (4 * T) * exp (4 * s))
      by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
    lra. }
  (* assemble *)
  assert (Hrhs : exp (INR (2 * k) * (s / T)) * exp (j * s) * exp (- (4 * a * exp (4 * T)) * s)
                 = exp ((- (4 * a * exp (4 * T) - j - INR (2 * k) / T)) * (T + s - T))).
  { rewrite <- !exp_plus. f_equal. field. lra. }
  replace (T + s - T) with s in Hrhs by ring.
  replace (t - T) with s by (unfold s; ring).
  rewrite <- Hrhs, H2.
  pose proof (pow_le (T + s) (2 * k) ltac:(lra)).
  pose proof (pow_le T (2 * k) ltac:(lra)).
  pose proof (exp_pos (j * T)). pose proof (exp_pos (j * s)).
  pose proof (exp_pos (- (a * exp (4 * (T + s))))).
  pose proof (exp_pos (- (a * exp (4 * T)))).
  pose proof (exp_pos (INR (2 * k) * (s / T))).
  pose proof (exp_pos (- (4 * a * exp (4 * T)) * s)).
  set (P := (T + s) ^ (2 * k)) in *. set (P0 := T ^ (2 * k)) in *.
  set (EK := exp (INR (2 * k) * (s / T))) in *.
  set (EJ := exp (j * T)) in *. set (Ej := exp (j * s)) in *.
  set (D := exp (- (a * exp (4 * (T + s))))) in *.
  set (D0 := exp (- (a * exp (4 * T)))) in *.
  set (Ds := exp (- (4 * a * exp (4 * T)) * s)) in *.
  replace (P0 * EJ * D0 * (EK * Ej * Ds)) with ((P0 * EK) * (EJ * Ej) * (D0 * Ds)) by ring.
  apply Rmult_le_compat; [apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]|lra| |exact H3].
  apply Rmult_le_compat_r; [apply Rmult_le_pos; lra|exact H1].
Qed.

(* 3. One dominated term. *)
Corollary tail_term f T I C k j a :
  0 < T -> 0 <= a -> 0 <= j -> 0 < lam_of k j a T -> RIntInf f T I ->
  (forall t, T <= t -> Rabs (f t) <= C * term k j a t) ->
  Rabs I <= C * term k j a T / lam_of k j a T.
Proof.
  intros HT Ha Hj Hl HI Hf.
  apply (tail_exp_majorant f T I _ _ Hl HI). intros t Ht.
  pose proof (Hf t Ht) as H. pose proof (Rabs_pos (f t)).
  pose proof (term_majorant k j a T t HT Ht Ha Hj).
  assert (HC : 0 <= C).
  { pose proof (Hf T (Rle_refl T)) as HfT. pose proof (Rabs_pos (f T)).
    assert (Hp : 0 < term k j a T).
    { unfold term. pose proof (pow_lt T (2 * k) HT). pose proof (exp_pos (j * T)).
      pose proof (exp_pos (- (a * exp (4 * T)))).
      apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; lra. }
    destruct (Rle_lt_dec 0 C) as [|Hn]; [assumption|].
    assert (C * term k j a T < 0) by (apply Rmult_neg_pos; lra). lra. }
  rewrite Rmult_assoc. eapply Rle_trans; [exact H|]. apply Rmult_le_compat_l; lra.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Rational instance: T = 1, k = 2, j = 9, a = pi.                  *)

Local Open Scope Q_scope.
Definition pi_lo : Q := 314159265 # 100000000.
Definition e4_lo : Q := 54598150033 # 1000000000.
Definition e9_hi : Q := 8103084 # 1000.
Definition dexp_hi : Q := 32180 # (10 ^ 79).          (* >= exp(-pi_lo*e4_lo) *)
Definition lam_lo : Q := 4 * pi_lo * e4_lo - 13.
Definition tail_hi : Q := 4 # (10 ^ 74).

Lemma tail_arith : Qle_bool (e9_hi * dexp_hi / lam_lo) tail_hi = true.
Proof. vm_compute. reflexivity. Qed.
Local Open Scope R_scope.

Theorem tail_instance f I :
  RIntInf f 1 I ->
  (forall t, 1 <= t -> Rabs (f t) <= term 2 9 PI t) ->
  Rabs I <= Q2R tail_hi.
Proof.
  intros HI Hf.
  pose proof QedAnalyticPi.PI_encl as [Hpl _].
  pose proof (QedAnalyticExp.exp_check_sound 4 12 6 64 e4_lo (54598150034 # 1000000000)
                ltac:(vm_compute; reflexivity)) as [He4 _].
  pose proof (QedAnalyticExp.exp_check_sound 9 12 8 64 (8103083 # 1000) e9_hi
                ltac:(vm_compute; reflexivity)) as [_ He9].
  pose proof (QedAnalyticExp.exp_check_sound (- (pi_lo * e4_lo)) 16 10 400 0 dexp_hi
                ltac:(vm_compute; reflexivity)) as [_ Hd].
  replace (Q2R 4) with 4 in He4 by (unfold Q2R; simpl; field).
  replace (Q2R 9) with 9 in He9 by (unfold Q2R; simpl; field).
  rewrite Q2R_opp, Q2R_mult in Hd.
  assert (Hpi : Q2R pi_lo = Q2R (314159265 # 100000000)) by reflexivity.
  assert (Hpos : 0 < Q2R pi_lo /\ 0 < Q2R e4_lo).
  { unfold pi_lo, e4_lo, Q2R; simpl; split; lra. }
  (* lam >= lam_lo > 0 *)
  assert (Hlam : Q2R lam_lo <= lam_of 2 9 PI 1).
  { unfold lam_lo, lam_of. rewrite Q2R_minus, !Q2R_mult.
    replace (Q2R 4) with 4 by (unfold Q2R; simpl; field).
    replace (Q2R 13) with 13 by (unfold Q2R; simpl; field).
    replace (INR (2 * 2)) with 4 by (simpl; ring). rewrite Rmult_1_r.
    change (Q2R pi_lo) with (Q2R (314159265 # 100000000)).
    assert (Q2R (314159265 # 100000000) * Q2R e4_lo <= PI * exp 4)
      by (apply Rmult_le_compat; lra).
    lra. }
  assert (Hlam0 : 0 < Q2R lam_lo) by (unfold lam_lo, pi_lo, e4_lo, Q2R; simpl; lra).
  assert (HT : term 2 9 PI 1 <= Q2R e9_hi * Q2R dexp_hi).
  { unfold term. rewrite pow1, Rmult_1_l, Rmult_1_r, Rmult_1_r.
    assert (Hx : exp (- (PI * exp 4)) <= exp (- (Q2R pi_lo * Q2R e4_lo))).
    { apply exp_le_mono. pose proof (exp_pos 4). nra. }
    pose proof (exp_pos 9). pose proof (exp_pos (- (PI * exp 4))).
    apply Rmult_le_compat; lra. }
  pose proof (tail_term f 1 I 1 2 9 PI ltac:(lra) ltac:(pose proof PI_RGT_0; lra) ltac:(lra)
                ltac:(lra) HI ltac:(intros t Ht; rewrite Rmult_1_l; apply Hf, Ht)) as H.
  rewrite Rmult_1_l in H.
  pose proof (Qle_bool_iff (e9_hi * dexp_hi / lam_lo) tail_hi) as [Ha _].
  apply Qle_Rle in Ha; [|exact tail_arith].
  rewrite Q2R_div, Q2R_mult in Ha by (intros Z; apply Qeq_eqR in Z;
    replace (Q2R 0) with 0 in Z by (unfold Q2R; simpl; field); lra).
  eapply Rle_trans; [exact H|]. eapply Rle_trans; [|exact Ha].
  pose proof (exp_pos 9). pose proof (exp_pos (- (PI * exp 4))).
  assert (0 <= term 2 9 PI 1).
  { unfold term. rewrite pow1.
    apply Rmult_le_pos; [apply Rmult_le_pos|]; try (left; apply exp_pos); lra. }
  unfold Rdiv. apply Rmult_le_compat; [lra| |exact HT|].
  - left. apply Rinv_0_lt_compat. lra.
  - apply Rinv_le_contravar; lra.
Qed.

Print Assumptions tail_exp_majorant.
Print Assumptions term_majorant.
Print Assumptions tail_term.
Print Assumptions tail_instance.
