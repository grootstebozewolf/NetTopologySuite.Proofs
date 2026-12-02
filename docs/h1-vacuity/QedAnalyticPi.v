(* QedAnalyticPi.v -- qedanalytic rung A2: a classic-free rational
   enclosure of PI.

   Risk check (Rocq 9.2 Stdlib, Print Assumptions):
     PI_ineq, PI2_3_2, PI2_1, PI2_lower_bound, Alt_PI_eq  -> classic
     Alt_PI_ineq, pre_cos_bound, pi2_int, cos_pi2, cos_PI2,
     cos_gt_0, cos_le_0                                   -> clean
   The tunable alternating-series bound reaches PI only through the
   arctan bridge `Alt_PI_eq`, which prints `classic`.  So this file avoids
   it and goes through cos instead:

     q in [0,2], cos_approx q (2n+1) > 0  ==>  2q < PI
     q in [0,2], cos_approx q (2n+2) < 0  ==>  PI < 2q

   (`pre_cos_bound` brackets cos on [-2,2] with no PI hypothesis; the
   positive case uses cos <= 0 on [PI/2, 3PI/2] and PI/2 = PI2 >= 7/8 from
   `pi2_int`; the negative case uses cos > 0 on (-PI/2, PI/2) and
   cos(PI/2) = 0.)  The Taylor partial sums are evaluated exactly in Q
   (`cosQ`, factorials in Z, never unary nat) and decided by `vm_compute`.

   Headline: `pi_lo_cert_sound`, `pi_hi_cert_sound`, `PI_encl`
   (3.14159265 < PI < 3.14159266).

   Probe lane (docs/h1-vacuity/); not in _CoqProject.full.
   Compile: rocq c docs/h1-vacuity/QedAnalyticPi.v  (Stdlib only)

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted; not yet human-reviewed.
     Assisted-by: Claude
*)
From Stdlib Require Import Reals QArith Qreals Lra Lia.

Local Open Scope Q_scope.

Fixpoint powQ (a : Q) (k : nat) : Q :=
  match k with O => 1 | S k' => a * powQ a k' end.

Fixpoint Zfact (k : nat) : Z :=
  match k with O => 1%Z | S k' => (Z.of_nat (S k') * Zfact k')%Z end.

Definition cos_termQ (a : Q) (i : nat) : Q :=
  powQ (-1) i * (powQ a (2 * i) / inject_Z (Zfact (2 * i))).

Fixpoint cosQ (a : Q) (n : nat) : Q :=
  match n with
  | O => cos_termQ a 0
  | S n' => cosQ a n' + cos_termQ a (S n')
  end.

Definition Qltb (a b : Q) : bool := negb (Qle_bool b a).

(* Boolean certificates; `n` is the Taylor order knob. *)
Definition pi_lo_cert (q : Q) (n : nat) : bool :=
  Qle_bool 0 q && Qle_bool q 2 && Qltb 0 (cosQ q (2 * n + 1)).
Definition pi_hi_cert (q : Q) (n : nat) : bool :=
  Qle_bool 0 q && Qle_bool q 2 && Qltb (cosQ q (2 * (n + 1))) 0.

Local Open Scope R_scope.

Lemma Qltb_spec a b : Qltb a b = true -> Q2R a < Q2R b.
Proof.
  unfold Qltb. intros H. apply Qlt_Rlt.
  apply Qnot_le_lt. intros Hle. apply Qle_bool_iff in Hle.
  rewrite Hle in H. discriminate.
Qed.

Lemma Q2R_powQ a k : Q2R (powQ a k) = Q2R a ^ k.
Proof.
  induction k as [|k IH]; simpl.
  - unfold Q2R; simpl; field.
  - now rewrite Q2R_mult, IH.
Qed.

Lemma Q2R_inject_Z z : Q2R (inject_Z z) = IZR z.
Proof. unfold Q2R, inject_Z; simpl. field. Qed.

Lemma Zfact_INR k : IZR (Zfact k) = INR (Factorial.fact k).
Proof.
  induction k as [|k IH].
  - reflexivity.
  - change (Zfact (S k)) with (Z.of_nat (S k) * Zfact k)%Z.
    change (Factorial.fact (S k)) with (S k * Factorial.fact k)%nat.
    rewrite mult_IZR, IH, <- INR_IZR_INZ, <- mult_INR. reflexivity.
Qed.

Lemma Zfact_pos k : (0 < Zfact k)%Z.
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (Zfact (S k)) with (Z.of_nat (S k) * Zfact k)%Z.
  apply Z.mul_pos_pos; lia.
Qed.

Lemma Q2R_0 : Q2R 0 = 0.
Proof. unfold Q2R; simpl. field. Qed.

Lemma Q2R_m1 : Q2R (-1) = -1.
Proof. unfold Q2R; simpl. field. Qed.

Lemma Q2R_cos_termQ a i : Q2R (cos_termQ a i) = cos_term (Q2R a) i.
Proof.
  unfold cos_termQ, cos_term.
  rewrite Q2R_mult, Q2R_div.
  - rewrite !Q2R_powQ, Q2R_m1, Q2R_inject_Z, Zfact_INR. reflexivity.
  - intros H. apply Qeq_eqR in H. rewrite Q2R_inject_Z, Q2R_0 in H.
    pose proof (Zfact_pos (2 * i)) as P. apply IZR_lt in P. lra.
Qed.

Lemma Q2R_cosQ a n : Q2R (cosQ a n) = cos_approx (Q2R a) n.
Proof.
  unfold cos_approx. induction n as [|n IH]; simpl cosQ; simpl sum_f_R0.
  - apply Q2R_cos_termQ.
  - now rewrite Q2R_plus, IH, Q2R_cos_termQ.
Qed.

Lemma PI2_eq : PI / 2 = PI2.
Proof. unfold PI. field. Qed.

Lemma cert_range q :
  Qle_bool 0 q = true -> Qle_bool q 2 = true -> -2 <= Q2R q <= 2 /\ 0 <= Q2R q.
Proof.
  intros H0 H2. apply Qle_bool_iff, Qle_Rle in H0. apply Qle_bool_iff, Qle_Rle in H2.
  rewrite Q2R_0 in H0. replace (Q2R 2) with 2 in H2 by (unfold Q2R; simpl; field).
  lra.
Qed.

(* cos q > 0 at q in [0,2] puts q strictly below PI/2. *)
Theorem pi_lo_cert_sound q n : pi_lo_cert q n = true -> 2 * Q2R q < PI.
Proof.
  unfold pi_lo_cert. intros H.
  apply andb_prop in H as [H Hc]. apply andb_prop in H as [H0 H2].
  destruct (cert_range q H0 H2) as [Hr Hnn].
  apply Qltb_spec in Hc. rewrite Q2R_0, Q2R_cosQ in Hc.
  destruct (pre_cos_bound (Q2R q) n (proj1 Hr) (proj2 Hr)) as [Hlb _].
  assert (Hpos : 0 < cos (Q2R q)) by lra.
  pose proof pi2_int as Hpi2. rewrite <- PI2_eq in Hpi2.
  destruct (Rlt_le_dec (Q2R q) (PI / 2)) as [Hlt|Hge]; [lra|].
  assert (Hle : Q2R q <= 3 * (PI / 2)) by lra.
  pose proof (cos_le_0 (Q2R q) Hge Hle). lra.
Qed.

(* cos q < 0 at q in [0,2] puts q strictly above PI/2. *)
Theorem pi_hi_cert_sound q n : pi_hi_cert q n = true -> PI < 2 * Q2R q.
Proof.
  unfold pi_hi_cert. intros H.
  apply andb_prop in H as [H Hc]. apply andb_prop in H as [H0 H2].
  destruct (cert_range q H0 H2) as [Hr Hnn].
  apply Qltb_spec in Hc. rewrite Q2R_0, Q2R_cosQ in Hc.
  destruct (pre_cos_bound (Q2R q) n (proj1 Hr) (proj2 Hr)) as [_ Hub].
  assert (Hneg : cos (Q2R q) < 0) by lra.
  pose proof PI_RGT_0 as Hpi.
  destruct (Rlt_le_dec (PI / 2) (Q2R q)) as [Hlt|Hle]; [lra|].
  destruct (Rle_lt_or_eq_dec _ _ Hle) as [Hl|He].
  - pose proof (cos_gt_0 (Q2R q) ltac:(lra) Hl). lra.
  - rewrite He, cos_PI2 in Hneg. lra.
Qed.

(* ------------------------------------------------------------------ *)
(* Instance: eight correct decimals.  q = PI/2 bounds 1.570796325 and
   1.57079633; Taylor order n = 5 (omitted term ~ q^24/24! < 1e-19, the
   margins |cos q| are ~ 1.8e-9 and ~ 3.2e-9).                          *)

Local Open Scope Q_scope.

Definition q_lo : Q := 1570796325 # 1000000000.
Definition q_hi : Q := 157079633 # 100000000.

Lemma q_lo_cert : pi_lo_cert q_lo 5 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma q_hi_cert : pi_hi_cert q_hi 5 = true.
Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.

Theorem PI_encl : Q2R (314159265 # 100000000) < PI < Q2R (314159266 # 100000000).
Proof.
  pose proof (pi_lo_cert_sound _ _ q_lo_cert) as Hl.
  pose proof (pi_hi_cert_sound _ _ q_hi_cert) as Hh.
  unfold q_lo, q_hi, Q2R in *; simpl in *. lra.
Qed.

Print Assumptions pi_lo_cert_sound.
Print Assumptions pi_hi_cert_sound.
Print Assumptions PI_encl.
