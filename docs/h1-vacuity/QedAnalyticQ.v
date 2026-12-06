(* QedAnalyticQ.v -- shared exact-rational helpers for the qedanalytic
   probes (A1 `QedAnalyticExp.v`, A2 `QedAnalyticPi.v`).

   Q-side: `powQ` (natural powers), `Zfact` (factorials in Z, never unary
   nat), `Qltb` (strict boolean order).  Q -> R bridges: `Q2R_0`, `Q2R_1`,
   `Q2R_inject_Z`, `Qltb_spec`, `Q2R_powQ`, `Zfact_INR`.

   No headline; this module only removes the duplicate copies the two
   probes used to carry.  `QedAnalyticExp.v` re-exports it, so downstream
   probes that `Require Import QedAnalyticExp` see the same names.

   Probe lane (docs/h1-vacuity/); not in _CoqProject.full.
   Compile: rocq c -Q docs/h1-vacuity QedProbe docs/h1-vacuity/QedAnalyticQ.v
            (Stdlib only)

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted; not yet human-reviewed.
     Assisted-by: Claude
*)
From Stdlib Require Import Reals QArith Qreals Factorial.

Local Open Scope Q_scope.

Fixpoint powQ (a : Q) (k : nat) : Q :=
  match k with O => 1 | S k' => a * powQ a k' end.

Fixpoint Zfact (k : nat) : Z :=
  match k with O => 1%Z | S k' => (Z.of_nat (S k') * Zfact k')%Z end.

Definition Qltb (a b : Q) : bool := negb (Qle_bool b a).

Local Open Scope R_scope.

Lemma Q2R_0 : Q2R 0 = 0.
Proof. unfold Q2R; simpl. field. Qed.
Lemma Q2R_1 : Q2R 1 = 1.
Proof. unfold Q2R; simpl. field. Qed.

Lemma Q2R_inject_Z z : Q2R (inject_Z z) = IZR z.
Proof. unfold Q2R, inject_Z; simpl. field. Qed.

Lemma Qltb_spec a b : Qltb a b = true -> Q2R a < Q2R b.
Proof.
  unfold Qltb. intros H. apply Qlt_Rlt.
  apply Qnot_le_lt. intros Hle. apply Qle_bool_iff in Hle.
  rewrite Hle in H. discriminate.
Qed.

Lemma Q2R_powQ a k : Q2R (powQ a k) = Q2R a ^ k.
Proof.
  induction k as [|k IH]; simpl; [apply Q2R_1|]. now rewrite Q2R_mult, IH.
Qed.

Lemma Zfact_INR k : IZR (Zfact k) = INR (fact k).
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (Zfact (S k)) with (Z.of_nat (S k) * Zfact k)%Z.
  change (fact (S k)) with (S k * fact k)%nat.
  rewrite mult_IZR, IH, <- INR_IZR_INZ, <- mult_INR. reflexivity.
Qed.
