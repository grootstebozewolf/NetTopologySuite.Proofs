(* QedAnalyticExp.v -- qedanalytic rung A1: rational enclosures of exp at
   rational points, classic-free.

   Layer `qedanalytic` of the qed chain
       qedinterval -> qedpoly -> qedroots -> qedanalytic -> qedjensen.

   For y >= 0 with c := y^(k+1)/(k+1)! < 1:
       S_k(y) <= exp y <= S_k(y) / (1 - c)            (`exp_small_encl`)
   where S_k is the degree-k Taylor partial sum (Stdlib's `E1 y k`).  The
   upper bound is a Lagrange-free tail estimate proved from the series
   alone: E1 y (k+1+N) <= E1 y k + c * E1 y N, using k! N! <= (k+N)!.

   Range reduction: exp |x| = exp(|x| / 2^m)^(2^m) (`exp_INR_mult`), with
   m squarings rounded OUTWARD to the dyadic grid 2^-p (`rdn`, `rup`), so
   the rationals stay small.  Negative x: exp x = 1 / exp |x|.  The checker
   returns `None` when the reduced argument is too large for the order k
   (c >= 1) or the lower bound has collapsed to 0; `Some (lo, hi)` is
   always sound.

   Built on ExpSeriesClean.v (E1_le_exp, exp_INR_mult), which avoids the
   `classic`-printing Stdlib exp lemmas.

   Headline: `exp_encl_sound`, `exp_check_sound`, instances `exp1_encl`, `expm100_encl`.

   Probe lane (docs/h1-vacuity/); not in _CoqProject.full.
   Compile: rocq c -Q theories NTS.Proofs theories/ExpSeriesClean.v
            rocq c -Q theories NTS.Proofs docs/h1-vacuity/QedAnalyticExp.v

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted; not yet human-reviewed.
     Assisted-by: Claude
*)
From Stdlib Require Import Reals QArith Qround Qreals Lra Lia Factorial.
From NTS.Proofs Require Import ExpSeriesClean.

(* ------------------------------------------------------------------ *)
(* Exact rational side.                                                *)

Local Open Scope Q_scope.

Fixpoint powQ (a : Q) (k : nat) : Q :=
  match k with O => 1 | S k' => a * powQ a k' end.

Fixpoint Zfact (k : nat) : Z :=
  match k with O => 1%Z | S k' => (Z.of_nat (S k') * Zfact k')%Z end.

Definition exp_termQ (y : Q) (i : nat) : Q := / inject_Z (Zfact i) * powQ y i.

Fixpoint expS (y : Q) (k : nat) : Q :=
  match k with
  | O => exp_termQ y 0
  | S k' => Qred (expS y k' + exp_termQ y (S k'))
  end.

Definition tailc (y : Q) (k : nat) : Q := powQ y (S k) / inject_Z (Zfact (S k)).

Definition Qltb (a b : Q) : bool := negb (Qle_bool b a).

(* Dyadic outward rounding at precision 2^-p. *)
Definition den (p : nat) : Z := Z.pow 2 (Z.of_nat p).
Definition rdn (p : nat) (q : Q) : Q :=
  inject_Z (Qfloor (q * inject_Z (den p))) / inject_Z (den p).
Definition rup (p : nat) (q : Q) : Q :=
  inject_Z (Qceiling (q * inject_Z (den p))) / inject_Z (den p).

Definition sq_step (p : nat) (lh : Q * Q) : Q * Q :=
  (rdn p (fst lh * fst lh), rup p (snd lh * snd lh)).

Fixpoint sq_iter (p m : nat) (lh : Q * Q) : Q * Q :=
  match m with O => lh | S m' => sq_step p (sq_iter p m' lh) end.

Definition absQ (x : Q) : Q := if Qle_bool 0 x then x else - x.

(* exp enclosure at x: order k, 2^m range reduction, precision 2^-p. *)
Definition exp_encl (x : Q) (k m p : nat) : option (Q * Q) :=
  let y := absQ x / inject_Z (den m) in
  let c := tailc y k in
  if Qltb c 1 then
    let s := expS y k in
    let '(l, h) := sq_iter p m (s, s / (1 - c)) in
    if Qle_bool 0 x then Some (l, h)
    else if Qltb 0 l then Some (rdn p (/ h), rup p (/ l)) else None
  else None.

(* ------------------------------------------------------------------ *)
(* Real side: the series tail bound.                                   *)

Local Open Scope R_scope.

Lemma fact_mul_le a b : (fact a * fact b <= fact (a + b))%nat.
Proof.
  induction b as [|b IH].
  - rewrite Nat.add_0_r. simpl. lia.
  - rewrite Nat.add_succ_r. simpl fact.
    replace (fact a * (fact b + b * fact b))%nat
      with (S b * (fact a * fact b))%nat by ring.
    replace (fact (a + b) + (a + b) * fact (a + b))%nat
      with (S (a + b) * fact (a + b))%nat by ring.
    apply Nat.mul_le_mono; lia.
Qed.

Lemma E1_S y n : E1 y (S n) = E1 y n + / INR (fact (S n)) * y ^ S n.
Proof. unfold E1. apply tech5. Qed.

Lemma E1_mono y n j : 0 <= y -> E1 y n <= E1 y (j + n).
Proof.
  intros Hy. induction j as [|j IH]; simpl; [lra|].
  rewrite E1_S. pose proof (e1_term_nonneg y (S (j + n)) Hy). lra.
Qed.

(* Tail invariant: E1 y (k+1+N) <= E1 y k + c E1 y N. *)
Lemma E1_tail y k N :
  0 <= y ->
  E1 y (S k + N) <= E1 y k + y ^ S k / INR (fact (S k)) * E1 y N.
Proof.
  intros Hy. induction N as [|N IH].
  - rewrite Nat.add_0_r, E1_S. unfold E1; simpl. unfold Rdiv. lra.
  - rewrite Nat.add_succ_r, E1_S, (E1_S y N).
    assert (Hterm :
      / INR (fact (S (S k + N))) * y ^ S (S k + N)
      <= y ^ S k / INR (fact (S k)) * (/ INR (fact (S N)) * y ^ S N)).
    { replace (S (S k + N)) with (S k + S N)%nat by lia.
      rewrite pow_add.
      pose proof (fact_mul_le (S k) (S N)) as Hf. apply le_INR in Hf.
      rewrite mult_INR in Hf.
      pose proof (INR_fact_lt_0 (S k)). pose proof (INR_fact_lt_0 (S N)).
      pose proof (pow_le y (S k) Hy). pose proof (pow_le y (S N) Hy).
      set (A := INR (fact (S k))) in *. set (B := INR (fact (S N))) in *.
      set (C := INR (fact (S k + S N))) in *.
      replace (y ^ S k / A * (/ B * y ^ S N)) with (y ^ S k * y ^ S N * / (A * B))
        by (field; lra).
      rewrite Rmult_comm. apply Rmult_le_compat_l; [nra|].
      apply Rinv_le_contravar; nra. }
    nra.
Qed.

Lemma E1_le_tail y k N :
  0 <= y -> E1 y N <= E1 y k + y ^ S k / INR (fact (S k)) * exp y.
Proof.
  intros Hy.
  pose proof (E1_mono y N (S k) Hy) as H1. rewrite Nat.add_comm in H1.
  pose proof (E1_tail y k N Hy) as H2.
  pose proof (E1_le_exp y N Hy) as H3.
  assert (0 <= y ^ S k / INR (fact (S k))).
  { unfold Rdiv. apply Rmult_le_pos; [apply pow_le; lra|].
    left. apply Rinv_0_lt_compat, INR_fact_lt_0. }
  rewrite Nat.add_comm in H2. nra.
Qed.

Theorem exp_small_encl y k :
  0 <= y -> y ^ S k / INR (fact (S k)) < 1 ->
  E1 y k <= exp y <= E1 y k / (1 - y ^ S k / INR (fact (S k))).
Proof.
  intros Hy Hc. split; [now apply E1_le_exp|].
  set (c := y ^ S k / INR (fact (S k))) in *.
  assert (Hlim : exp y <= E1 y k + c * exp y).
  { apply (@Rle_cv_lim (E1 y) (fun _ => E1 y k + c * exp y) _ _
             (fun N => E1_le_tail y k N Hy) (E1_cvg y) (Un_cv_const _)). }
  apply (Rmult_le_reg_r (1 - c)); [lra|].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
Qed.

(* ------------------------------------------------------------------ *)
(* Bridges Q -> R.                                                     *)

Lemma Q2R_0 : Q2R 0 = 0.
Proof. unfold Q2R; simpl. field. Qed.
Lemma Q2R_1 : Q2R 1 = 1.
Proof. unfold Q2R; simpl. field. Qed.

Lemma Qltb_spec a b : Qltb a b = true -> Q2R a < Q2R b.
Proof.
  unfold Qltb. intros H. apply Qlt_Rlt.
  apply Qnot_le_lt. intros Hle. apply Qle_bool_iff in Hle.
  rewrite Hle in H. discriminate.
Qed.

Lemma Qle_bool_R a b : Qle_bool a b = true -> Q2R a <= Q2R b.
Proof. intros H. now apply Qle_Rle, Qle_bool_iff. Qed.

Lemma Qle_bool_false_R a b : Qle_bool a b = false -> Q2R b < Q2R a.
Proof.
  intros H. apply Qlt_Rlt, Qnot_le_lt. intros Hle.
  apply Qle_bool_iff in Hle. congruence.
Qed.

Lemma Q2R_powQ a k : Q2R (powQ a k) = Q2R a ^ k.
Proof.
  induction k as [|k IH]; simpl; [apply Q2R_1|]. now rewrite Q2R_mult, IH.
Qed.

Lemma Q2R_inject_Z z : Q2R (inject_Z z) = IZR z.
Proof. unfold Q2R, inject_Z; simpl. field. Qed.

Lemma Zfact_INR k : IZR (Zfact k) = INR (fact k).
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (Zfact (S k)) with (Z.of_nat (S k) * Zfact k)%Z.
  change (fact (S k)) with (S k * fact k)%nat.
  rewrite mult_IZR, IH, <- INR_IZR_INZ, <- mult_INR. reflexivity.
Qed.

Lemma Q2R_Zfact k : Q2R (inject_Z (Zfact k)) = INR (fact k).
Proof. now rewrite Q2R_inject_Z, Zfact_INR. Qed.

Lemma Zfact_nz k : ~ inject_Z (Zfact k) == 0.
Proof.
  intros H. apply Qeq_eqR in H. rewrite Q2R_Zfact, Q2R_0 in H.
  pose proof (INR_fact_lt_0 k). lra.
Qed.

(* `expS` reduces after each addition: same rational, but unreduced sums
   multiply denominators (9024 vs 1055 bits at k = 16 for a 10^17
   denominator argument). *)
Lemma Q2R_Qred q : Q2R (Qred q) = Q2R q.
Proof. apply Qeq_eqR, Qred_correct. Qed.

Lemma Q2R_expS y k : Q2R (expS y k) = E1 (Q2R y) k.
Proof.
  unfold E1. induction k as [|k IH]; cbn [expS sum_f_R0];
    unfold exp_termQ.
  - rewrite Q2R_mult, Q2R_inv, Q2R_Zfact, Q2R_powQ; [reflexivity|apply Zfact_nz].
  - rewrite Q2R_Qred, Q2R_plus, IH, Q2R_mult, Q2R_inv, Q2R_Zfact, Q2R_powQ;
      [reflexivity|apply Zfact_nz].
Qed.

Lemma Q2R_tailc y k : Q2R (tailc y k) = Q2R y ^ S k / INR (fact (S k)).
Proof.
  unfold tailc. rewrite Q2R_div, Q2R_powQ, Q2R_Zfact; [reflexivity|apply Zfact_nz].
Qed.

Lemma den_pos p : 0 < Q2R (inject_Z (den p)).
Proof.
  rewrite Q2R_inject_Z. apply IZR_lt. unfold den.
  apply Z.pow_pos_nonneg; lia.
Qed.

Lemma den_nz p : ~ inject_Z (den p) == 0.
Proof.
  intros H. apply Qeq_eqR in H. rewrite Q2R_0 in H. pose proof (den_pos p). lra.
Qed.

Lemma den_pow p : Q2R (inject_Z (den p)) = INR (2 ^ p).
Proof.
  rewrite Q2R_inject_Z, pow_INR. unfold den.
  rewrite <- pow_IZR. reflexivity.
Qed.

Lemma rdn_le p q : Q2R (rdn p q) <= Q2R q.
Proof.
  unfold rdn. rewrite Q2R_div by apply den_nz.
  pose proof (Qle_Rle _ _ (Qfloor_le (q * inject_Z (den p)))) as H.
  rewrite Q2R_mult in H. pose proof (den_pos p).
  apply (Rmult_le_reg_r (Q2R (inject_Z (den p)))); [lra|].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l; lra.
Qed.

Lemma rup_ge p q : Q2R q <= Q2R (rup p q).
Proof.
  unfold rup. rewrite Q2R_div by apply den_nz.
  pose proof (Qle_Rle _ _ (Qle_ceiling (q * inject_Z (den p)))) as H.
  rewrite Q2R_mult in H. pose proof (den_pos p).
  apply (Rmult_le_reg_r (Q2R (inject_Z (den p)))); [lra|].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l; lra.
Qed.

Lemma rdn_nonneg p q : 0 <= Q2R q -> 0 <= Q2R (rdn p q).
Proof.
  intros Hq. unfold rdn. rewrite Q2R_div by apply den_nz.
  pose proof (den_pos p). apply Rmult_le_pos; [|left; now apply Rinv_0_lt_compat].
  rewrite Q2R_inject_Z. apply IZR_le.
  change 0%Z with (Qfloor 0). apply Qfloor_resp_le.
  apply Rle_Qle. rewrite Q2R_mult, Q2R_0. apply Rmult_le_pos; lra.
Qed.

(* ------------------------------------------------------------------ *)
(* Squaring and inversion keep enclosures.                             *)

Lemma sq_iter_sound p m (l h : Q) e :
  0 <= Q2R l -> Q2R l <= e <= Q2R h ->
  let lh := sq_iter p m (l, h) in
  0 <= Q2R (fst lh) /\ Q2R (fst lh) <= e ^ (2 ^ m) <= Q2R (snd lh).
Proof.
  intros Hl He. induction m as [|m IH].
  - simpl. lra.
  - assert (Hp : e ^ (2 ^ S m) = e ^ (2 ^ m) * e ^ (2 ^ m)).
    { rewrite Nat.pow_succ_r', Nat.mul_comm, pow_mult. ring. }
    simpl sq_iter. rewrite Hp.
    destruct (sq_iter p m (l, h)) as [l' h'] eqn:E. simpl in IH |- *.
    destruct IH as [Hl' [Hlo Hhi]].
    set (E' := e ^ 2 ^ m) in *.
    pose proof (rdn_le p (l' * l')) as R1. pose proof (rup_ge p (h' * h')) as R2.
    rewrite Q2R_mult in R1, R2.
    split; [apply rdn_nonneg; rewrite Q2R_mult; nra|]. split; nra.
Qed.

Lemma inv_encl p (l h : Q) E :
  0 < Q2R l -> Q2R l <= E <= Q2R h ->
  Q2R (rdn p (/ h)) <= / E <= Q2R (rup p (/ l)).
Proof.
  intros Hl HE.
  assert (Hh : ~ h == 0) by (intros Z; apply Qeq_eqR in Z; rewrite Q2R_0 in Z; lra).
  assert (Hl0 : ~ l == 0) by (intros Z; apply Qeq_eqR in Z; rewrite Q2R_0 in Z; lra).
  pose proof (rdn_le p (/ h)) as R1. pose proof (rup_ge p (/ l)) as R2.
  rewrite Q2R_inv in R1, R2 by assumption.
  split.
  - eapply Rle_trans; [exact R1|]. apply Rinv_le_contravar; lra.
  - eapply Rle_trans; [|exact R2]. apply Rinv_le_contravar; lra.
Qed.

(* ------------------------------------------------------------------ *)
(* A1 HEADLINE.                                                        *)

Theorem exp_encl_sound x k m p lo hi :
  exp_encl x k m p = Some (lo, hi) ->
  Q2R lo <= exp (Q2R x) <= Q2R hi.
Proof.
  unfold exp_encl.
  set (y := (absQ x / inject_Z (den m))%Q).
  destruct (Qltb (tailc y k) 1) eqn:Ec; [|discriminate].
  apply Qltb_spec in Ec. rewrite Q2R_tailc, Q2R_1 in Ec.
  (* |x| as a real, and y = |x| / 2^m *)
  assert (Habs : Q2R (absQ x) = Rabs (Q2R x)).
  { unfold absQ. destruct (Qle_bool 0 x) eqn:Ex.
    - apply Qle_bool_R in Ex. rewrite Q2R_0 in Ex. rewrite Rabs_right; lra.
    - apply Qle_bool_false_R in Ex. rewrite Q2R_0 in Ex.
      rewrite Q2R_opp, Rabs_left; lra. }
  assert (Hy : Q2R y = Rabs (Q2R x) / INR (2 ^ m)).
  { unfold y. rewrite Q2R_div by apply den_nz. now rewrite Habs, den_pow. }
  assert (Hy0 : 0 <= Q2R y).
  { rewrite Hy. pose proof (den_pos m). rewrite den_pow in H.
    apply Rmult_le_pos; [apply Rabs_pos|left; now apply Rinv_0_lt_compat]. }
  assert (Hred : exp (Rabs (Q2R x)) = exp (Q2R y) ^ (2 ^ m)).
  { rewrite <- exp_INR_mult. f_equal. rewrite Hy. field.
    pose proof (den_pos m). rewrite den_pow in H. lra. }
  destruct (exp_small_encl (Q2R y) k Hy0 Ec) as [Es1 Es2].
  set (c := tailc y k).
  assert (Hden : ~ (1 - c)%Q == 0%Q).
  { intros Z. apply Qeq_eqR in Z. unfold c in Z.
    rewrite Q2R_minus, Q2R_tailc, Q2R_1, Q2R_0 in Z. lra. }
  assert (Hs0 : 0 <= Q2R (expS y k)).
  { rewrite Q2R_expS. pose proof (E1_mono (Q2R y) 0 k Hy0) as M.
    rewrite Nat.add_0_r in M. eapply Rle_trans; [|exact M].
    unfold E1; simpl. lra. }
  assert (Hin : Q2R (expS y k) <= exp (Q2R y) <= Q2R (expS y k / (1 - c))).
  { rewrite Q2R_div, Q2R_minus by exact Hden.
    unfold c. rewrite Q2R_expS, Q2R_tailc, Q2R_1. lra. }
  pose proof (sq_iter_sound p m _ _ _ Hs0 Hin) as Hsq.
  cbv zeta in Hsq.
  destruct (sq_iter p m (expS y k, (expS y k / (1 - c))%Q)) as [l h].
  simpl in Hsq. rewrite <- Hred in Hsq.
  destruct Hsq as [Hl0 [Hlo Hhi]].
  destruct (Qle_bool 0 x) eqn:Ex.
  - intros H; injection H as <- <-.
    apply Qle_bool_R in Ex. rewrite Q2R_0 in Ex.
    rewrite Rabs_right in Hlo, Hhi by lra. lra.
  - destruct (Qltb 0 l) eqn:El; [|discriminate].
    intros H; injection H as <- <-.
    apply Qltb_spec in El. rewrite Q2R_0 in El.
    apply Qle_bool_false_R in Ex. rewrite Q2R_0 in Ex.
    rewrite Rabs_left in Hlo, Hhi by lra.
    assert (Hinv : exp (Q2R x) = / exp (- Q2R x)).
    { pose proof (exp_pos (- Q2R x)).
      apply (Rmult_eq_reg_r (exp (- Q2R x))); [|lra].
      rewrite Rinv_l by lra. rewrite <- exp_plus.
      replace (Q2R x + - Q2R x) with 0 by ring. apply exp_0. }
    rewrite Hinv. apply inv_encl; lra.
Qed.

(* Boolean checker form: the instances below go through it, so the
   kernel only re-checks one `vm_compute` cast (an `eexists` on the
   witnesses made `Qed` re-reduce them lazily: 80 s instead of 1 s). *)
Definition exp_check (x : Q) (k m p : nat) (L H : Q) : bool :=
  match exp_encl x k m p with
  | Some (lo, hi) => Qle_bool L lo && Qle_bool hi H
  | None => false
  end.

Theorem exp_check_sound x k m p L H :
  exp_check x k m p L H = true -> Q2R L <= exp (Q2R x) <= Q2R H.
Proof.
  unfold exp_check. destruct (exp_encl x k m p) as [[lo hi]|] eqn:E; [|discriminate].
  intros C. apply andb_prop in C as [Hl Hh].
  apply Qle_bool_R in Hl. apply Qle_bool_R in Hh.
  pose proof (exp_encl_sound _ _ _ _ _ _ E). lra.
Qed.

(* ------------------------------------------------------------------ *)
(* Instances.  Widths are recorded in the hunt ticket.                 *)

Theorem exp1_encl :
  Q2R (2718281828 # 1000000000) <= exp 1 <= Q2R (2718281829 # 1000000000).
Proof.
  pose proof (exp_check_sound 1 12 4 64 (2718281828 # 1000000000) (2718281829 # 1000000000) ltac:(vm_compute; reflexivity)) as S.
  replace (Q2R 1) with 1 in S by (unfold Q2R; simpl; field). exact S.
Qed.

(* exp(-100) = 3.720075976020836e-44 *)
Theorem expm100_encl :
  Q2R (3720075976 # 100000000000000000000000000000000000000000000000000000) <= exp (-100)
  <= Q2R (3720075977 # 100000000000000000000000000000000000000000000000000000).
Proof.
  pose proof (exp_check_sound (-100) 16 10 400
    (3720075976 # 100000000000000000000000000000000000000000000000000000)
    (3720075977 # 100000000000000000000000000000000000000000000000000000) ltac:(vm_compute; reflexivity)) as S.
  replace (Q2R (-100)) with (-100) in S by (unfold Q2R; simpl; field). exact S.
Qed.

Print Assumptions exp_small_encl.
Print Assumptions exp_encl_sound.
Print Assumptions exp_check_sound.
Print Assumptions exp1_encl.
Print Assumptions expm100_encl.
