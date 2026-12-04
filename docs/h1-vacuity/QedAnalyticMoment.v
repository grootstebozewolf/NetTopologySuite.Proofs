(* QedAnalyticMoment.v -- qedanalytic rung A5b: certified rational
   enclosures of the finite moment parts  int_0^1 t^(2k) Phi(t) dt.

   Layer `qedanalytic` of the qed chain
       qedinterval -> qedpoly -> qedroots -> qedanalytic -> qedjensen.

   Method (first order, no derivative bounds):
     * [0,1] is cut into c equal cells.  On a cell [x, y] every summand of
       t^(2k) phi_n(t) is a product of four nonnegative monotone factors,
         2 pi^2 n^4 * t^(2k) * e^(9t) * E_n(t),   3 pi n^2 * t^(2k) * e^(5t) * E_n(t),
       with E_n(t) = exp(-pi n^2 e^(4t)) decreasing; so each is enclosed by
       its factors at the cell ends (`nterm_sound`).
     * n = 1, 2, 3 are summed explicitly; the rest of the series is the A3
       remainder (10/9) amaj 4 t <= Rm (`Rm_sound`).
     * Rational enclosures of e^(4x), e^(5x), e^(9x), E_n come from A1's
       `exp_encl` (outward-rounded); arguments of E_n are rounded outward
       to 2^-20 and capped at 40 (exp(-40) < 5e-18), both sound by
       monotonicity of exp.
     * Cells are glued with RInt_chasles; existence of every piece is A5a's
       `moment_RInt` (`gsum_sound`).

   Headline: `moment_check_sound` (checker form, vm_compute), instance
   `m0_finite_encl`: 0.037 <= int_0^1 Phi <= 0.090 (64 cells).

   Width is first order (about 3.4/c absolute, 54/c relative for k = 0);
   the measured width/cost table is in the hunt ticket.

   Probe lane (docs/h1-vacuity/); not in _CoqProject.full.
   Compile (after the earlier qedanalytic probes):
     rocq c -Q theories NTS.Proofs -Q docs/h1-vacuity QedProbe docs/h1-vacuity/QedAnalyticMoment.v

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted; not yet human-reviewed.
     Assisted-by: Claude
*)
From Stdlib Require Import Reals QArith Qround Qreals Lra Lia.
From NTS.Proofs Require Import ExpSeriesClean TaggedIntegral TaggedIntegralChange.
From QedProbe Require Import QedAnalyticExp.
From QedProbe Require Import QedAnalyticTail QedAnalyticPhi QedAnalyticLocalInt.
From QedProbe Require QedAnalyticPi.

(* ------------------------------------------------------------------ *)
(* Computation.  Every match on an option carries an explicit `return`:
   without it, return-type inference normalizes `exp_encl` on concrete
   arguments during elaboration (9 s for one match, 27 s for
   `moment_encl`).                                                      *)

Local Open Scope Q_scope.

Definition pl : Q := 314159265 # 100000000.
Definition ph : Q := 314159266 # 100000000.
Definition EK := 6%nat.
Definition EM := 8%nat.
Definition EP := 48%nat.
Definition RP := 60%nat.
Definition AP := 20%nat.
Definition CAP : Q := 40.

Definition encl (x : Q) := exp_encl x EK EM EP.
Definition nQ (n : nat) : Q := inject_Z (Z.of_nat n).
Definition lo0 (l : Q) : Q := if Qle_bool 0 l then l else 0.
Definition Qmin' (a b : Q) : Q := if Qle_bool a b then a else b.

(* exp(-a), given 0 <= alo <= a <= ahi *)
Definition Eneg (alo ahi : Q) : option (Q * Q) :=
  let lo := if Qle_bool CAP ahi then Some 0
            else match encl (- ahi) return option Q with Some (l, _) => Some (lo0 l) | None => None end in
  let hi := match encl (- Qmin' alo CAP) return option Q with Some (_, h) => Some h | None => None end in
  match lo, hi return option (Q * Q) with Some l, Some h => Some (l, h) | _, _ => None end.

(* E_n = exp(-pi n^2 u), given u in [fst u, snd u] *)
Definition Een (n : nat) (u : Q * Q) : option (Q * Q) :=
  Eneg (rdn AP (pl * (nQ n * nQ n) * fst u)) (rup AP (ph * (nQ n * nQ n) * snd u)).

Definition encl0 (x : Q) : option (Q * Q) :=
  match encl x return option (Q * Q) with Some (l, h) => Some (lo0 l, h) | None => None end.

(* point data: e^(4x), e^(5x), e^(9x), E_1, E_2, E_3 *)
Definition pt := ((Q * Q) * (Q * Q) * (Q * Q) * (Q * Q) * (Q * Q) * (Q * Q))%type.

Definition point (x : Q) : option pt :=
  match encl0 (4 * x), encl0 (5 * x), encl0 (9 * x) return option pt with
  | Some u, Some a, Some b =>
      match Een 1 u, Een 2 u, Een 3 u return option pt with
      | Some e1, Some e2, Some e3 => Some (u, a, b, e1, e2, e3)
      | _, _, _ => None end
  | _, _, _ => None end.

Definition nterm (k n : nat) (x y : Q) (e5x e9x e5y e9y Ex Ey : Q * Q) : Q * Q :=
  let n2 := nQ n * nQ n in let n4 := n2 * n2 in
  let xk := powQ x (2 * k) in let yk := powQ y (2 * k) in
  let Pl := 2 * pl * pl * n4 * xk * fst e9x * fst Ey in
  let Ph := 2 * ph * ph * n4 * yk * snd e9y * snd Ex in
  let Ql := 3 * pl * n2 * xk * fst e5x * fst Ey in
  let Qh := 3 * ph * n2 * yk * snd e5y * snd Ex in
  (rdn RP (Pl - Qh), rup RP (Ph - Ql)).

Definition cell (k : nat) (x y : Q) (px py : pt) : Q * Q :=
  let '(_, a5, a9, x1, x2, x3) := px in
  let '(_, b5, b9, y1, y2, y3) := py in
  let '(l1, h1) := nterm k 1 x y a5 a9 b5 b9 x1 y1 in
  let '(l2, h2) := nterm k 2 x y a5 a9 b5 b9 x2 y2 in
  let '(l3, h3) := nterm k 3 x y a5 a9 b5 b9 x3 y3 in
  (Qred (l1 + l2 + l3), Qred (h1 + h2 + h3)).

Fixpoint gsum (k : nat) (Rm : Q) (c : nat) (x h : Q) (px : pt) : option (Q * Q) :=
  match c with
  | O => Some (0, 0)
  | S c' =>
      let y := Qred (x + h) in
      match point y return option (Q * Q) with
      | Some py =>
          let '(l, u) := cell k x y px py in
          match gsum k Rm c' y h py return option (Q * Q) with
          | Some (L, U) => Some (Qred ((l - Rm) * h + L), Qred ((u + Rm) * h + U))
          | None => None
          end
      | None => None
      end
  end.

(* remainder constant for n >= 4 on [0, 1]; computed once, at high precision *)
Definition Rm_q : option Q :=
  match exp_encl 9 10 8 200, exp_encl 5 10 8 200, exp_encl (- (pl * 16)) 10 8 200 return option Q with
  | Some (_, e9), Some (_, e5), Some (_, Eh) =>
      Some ((10 # 9) * (2 * ph * ph * e9 + 3 * ph * e5) * 256 * Eh)
  | _, _, _ => None
  end.

Definition moment_encl (k c : nat) : option (Q * Q) :=
  match Rm_q, point 0 return option (Q * Q) with
  | Some r, Some p0 => gsum k r c 0 (/ inject_Z (Z.of_nat c)) p0
  | _, _ => None
  end.

Definition moment_check (k c : nat) (L H : Q) : bool :=
  match moment_encl k c return bool with
  | Some (lo, hi) => Qle_bool L lo && Qle_bool hi H
  | None => false
  end.

(* ------------------------------------------------------------------ *)
(* Soundness.                                                          *)

Local Open Scope R_scope.

Definition E (n : nat) (t : R) : R := exp (- (PI * INR n ^ 2 * exp (4 * t))).

Definition encl_ok (lh : Q * Q) (v : R) : Prop :=
  0 <= Q2R (fst lh) /\ Q2R (fst lh) <= v /\ v <= Q2R (snd lh).

Lemma Q2R_pl : Q2R pl <= PI.
Proof. destruct QedAnalyticPi.PI_encl as [H _]. unfold pl. lra. Qed.
Lemma Q2R_ph : PI <= Q2R ph.
Proof. destruct QedAnalyticPi.PI_encl as [_ H]. unfold ph. lra. Qed.
Lemma Q2R_pl_pos : 0 < Q2R pl.
Proof. unfold pl, Q2R; simpl. lra. Qed.

Lemma Q2R_nQ n : Q2R (nQ n) = INR n.
Proof. unfold nQ. rewrite Q2R_inject_Z. symmetry. apply INR_IZR_INZ. Qed.

Lemma lo0_ok l v : Q2R l <= v -> 0 <= v -> 0 <= Q2R (lo0 l) /\ Q2R (lo0 l) <= v.
Proof.
  unfold lo0. destruct (Qle_bool 0 l) eqn:E0.
  - apply Qle_bool_R in E0. rewrite Q2R_0 in E0. lra.
  - rewrite Q2R_0. lra.
Qed.

Lemma encl_sound x l h : encl x = Some (l, h) -> Q2R l <= exp (Q2R x) <= Q2R h.
Proof. exact (exp_encl_sound x EK EM EP l h). Qed.

Lemma encl0_sound x lh : encl0 x = Some lh -> encl_ok lh (exp (Q2R x)).
Proof.
  unfold encl0. destruct (encl x) as [[l h]|] eqn:Ee; [|discriminate].
  intros H; injection H as <-. apply encl_sound in Ee.
  pose proof (exp_pos (Q2R x)). pose proof (lo0_ok l (exp (Q2R x)) ltac:(lra) ltac:(lra)).
  unfold encl_ok; simpl. lra.
Qed.

Lemma Qmin'_le a b : Q2R (Qmin' a b) <= Q2R a /\ Q2R (Qmin' a b) <= Q2R b.
Proof.
  unfold Qmin'. destruct (Qle_bool a b) eqn:Eab.
  - apply Qle_bool_R in Eab. lra.
  - apply Qle_bool_false_R in Eab. lra.
Qed.

Lemma Eneg_sound alo ahi a lh :
  Eneg alo ahi = Some lh -> Q2R alo <= a <= Q2R ahi -> encl_ok lh (exp (- a)).
Proof.
  unfold Eneg. intros H Ha.
  destruct (Qle_bool CAP ahi) eqn:Ec;
    [|destruct (encl (- ahi)) as [[l1 h1]|] eqn:E1; [|discriminate]];
    destruct (encl (- Qmin' alo CAP)) as [[l2 h2]|] eqn:E2; try discriminate;
    injection H as <-; apply encl_sound in E2; rewrite Q2R_opp in E2;
    pose proof (Qmin'_le alo CAP) as [M1 _];
    assert (Hhi : exp (- a) <= exp (- Q2R (Qmin' alo CAP))) by (apply exp_le_mono; lra);
    pose proof (exp_pos (- a)); unfold encl_ok; simpl.
  - rewrite Q2R_0. lra.
  - apply encl_sound in E1. rewrite Q2R_opp in E1.
    assert (exp (- Q2R ahi) <= exp (- a)) by (apply exp_le_mono; lra).
    pose proof (lo0_ok l1 (exp (- a)) ltac:(lra) ltac:(lra)). lra.
Qed.

Lemma Een_sound n u lh e4 :
  Een n u = Some lh -> 0 <= Q2R (fst u) -> Q2R (fst u) <= e4 <= Q2R (snd u) ->
  encl_ok lh (exp (- (PI * INR n ^ 2 * e4))).
Proof.
  unfold Een. intros H Hu0 Hu. apply (Eneg_sound _ _ _ _ H).
  pose proof Q2R_pl. pose proof Q2R_ph. pose proof Q2R_pl_pos.
  assert (Hn : 0 <= INR n ^ 2) by (apply pow_le, pos_INR).
  pose proof (rdn_le AP (pl * (nQ n * nQ n) * fst u)) as R1.
  pose proof (rup_ge AP (ph * (nQ n * nQ n) * snd u)) as R2.
  rewrite !Q2R_mult, Q2R_nQ in R1, R2.
  replace (INR n * INR n) with (INR n ^ 2) in R1, R2 by ring.
  split.
  - eapply Rle_trans; [exact R1|].
    apply Rmult_le_compat; [apply Rmult_le_pos; lra|lra|apply Rmult_le_compat_r; lra|lra].
  - eapply Rle_trans; [|exact R2].
    apply Rmult_le_compat; [apply Rmult_le_pos; lra|lra|apply Rmult_le_compat_r; lra|lra].
Qed.

Definition point_ok (x : R) (p : pt) : Prop :=
  let '(u, a, b, e1, e2, e3) := p in
  encl_ok u (exp (4 * x)) /\ encl_ok a (exp (5 * x)) /\ encl_ok b (exp (9 * x)) /\
  encl_ok e1 (E 1 x) /\ encl_ok e2 (E 2 x) /\ encl_ok e3 (E 3 x).

Lemma point_sound x p : point x = Some p -> point_ok (Q2R x) p.
Proof.
  unfold point.
  destruct (encl0 (4 * x)) as [u|] eqn:Eu; [|discriminate].
  destruct (encl0 (5 * x)) as [a|] eqn:Ea; [|discriminate].
  destruct (encl0 (9 * x)) as [b|] eqn:Eb; [|discriminate].
  destruct (Een 1 u) as [e1|] eqn:E1; [|discriminate].
  destruct (Een 2 u) as [e2|] eqn:E2; [|discriminate].
  destruct (Een 3 u) as [e3|] eqn:E3; [|discriminate].
  intros H; injection H as <-.
  apply encl0_sound in Eu, Ea, Eb. rewrite Q2R_mult in Eu, Ea, Eb.
  replace (Q2R 4) with 4 in Eu by (unfold Q2R; simpl; field).
  replace (Q2R 5) with 5 in Ea by (unfold Q2R; simpl; field).
  replace (Q2R 9) with 9 in Eb by (unfold Q2R; simpl; field).
  destruct Eu as [U0 U1].
  simpl. unfold E.
  exact (conj (conj U0 U1) (conj Ea (conj Eb (conj (Een_sound 1 u e1 _ E1 U0 U1)
          (conj (Een_sound 2 u e2 _ E2 U0 U1) (Een_sound 3 u e3 _ E3 U0 U1)))))).
Qed.

Lemma E_anti n s t : s <= t -> E n t <= E n s.
Proof.
  intros H. unfold E. apply exp_le_mono.
  assert (exp (4 * s) <= exp (4 * t)) by (apply exp_le_mono; lra).
  pose proof PI_gt_3. assert (0 <= INR n ^ 2) by (apply pow_le, pos_INR).
  assert (0 <= PI * INR n ^ 2) by (apply Rmult_le_pos; lra).
  apply Ropp_le_contravar. apply Rmult_le_compat_l; lra.
Qed.

Lemma mono4' a b c d A B C D :
  0 <= a -> a <= A -> 0 <= b -> b <= B -> 0 <= c -> c <= C -> 0 <= d -> d <= D ->
  a * b * c * d <= A * B * C * D.
Proof. intros. apply mono4; lra. Qed.

Lemma nterm_sound k n x y t e5x e9x e5y e9y Ex Ey :
  (1 <= n)%nat -> 0 <= Q2R x -> Q2R x <= t <= Q2R y ->
  encl_ok e5x (exp (5 * Q2R x)) -> encl_ok e9x (exp (9 * Q2R x)) ->
  encl_ok e5y (exp (5 * Q2R y)) -> encl_ok e9y (exp (9 * Q2R y)) ->
  encl_ok Ex (E n (Q2R x)) -> encl_ok Ey (E n (Q2R y)) ->
  let lh := nterm k n x y e5x e9x e5y e9y Ex Ey in
  Q2R (fst lh) <= t ^ (2 * k) * phi n t <= Q2R (snd lh).
Proof.
  intros Hn Hx Ht [A5 [A5l A5h]] [A9 [A9l A9h]] [B5 [B5l B5h]] [B9 [B9l B9h]]
         [X0 [Xl Xh]] [Y0 [Yl Yh]].
  unfold nterm; cbv zeta; cbn [fst snd].
  pose proof Q2R_pl. pose proof Q2R_ph. pose proof Q2R_pl_pos.
  set (nn := INR n). assert (Hnn : 1 <= nn) by (unfold nn; apply (le_INR 1); exact Hn).
  (* real form of the summand *)
  assert (Eq : t ^ (2 * k) * phi n t
     = 2 * PI ^ 2 * nn ^ 4 * t ^ (2 * k) * exp (9 * t) * E n t
       - 3 * PI * nn ^ 2 * t ^ (2 * k) * exp (5 * t) * E n t)
    by (unfold phi, E, nn; ring).
  rewrite Eq.
  (* monotone factors *)
  assert (Tk : Q2R x ^ (2 * k) <= t ^ (2 * k) <= Q2R y ^ (2 * k))
    by (split; apply pow_le_mono; lra).
  assert (T0 : 0 <= Q2R x ^ (2 * k)) by (apply pow_le; lra).
  assert (F9 : exp (9 * Q2R x) <= exp (9 * t) <= exp (9 * Q2R y))
    by (split; apply exp_le_mono; lra).
  assert (F5 : exp (5 * Q2R x) <= exp (5 * t) <= exp (5 * Q2R y))
    by (split; apply exp_le_mono; lra).
  assert (FE : E n (Q2R y) <= E n t <= E n (Q2R x))
    by (split; apply E_anti; lra).
  assert (C1 : 2 * Q2R pl * Q2R pl * (nn * nn * (nn * nn)) <= 2 * PI ^ 2 * nn ^ 4
               <= 2 * Q2R ph * Q2R ph * (nn * nn * (nn * nn))).
  { assert (0 <= nn * nn * (nn * nn)) by nra.
    replace (nn ^ 4) with (nn * nn * (nn * nn)) by ring.
    split; apply Rmult_le_compat_r; [lra| |lra|]; simpl; nra. }
  assert (C2 : 3 * Q2R pl * (nn * nn) <= 3 * PI * nn ^ 2 <= 3 * Q2R ph * (nn * nn)).
  { replace (nn ^ 2) with (nn * nn) by ring. split; apply Rmult_le_compat_r; nra. }
  assert (P0 : 0 <= 2 * Q2R pl * Q2R pl * (nn * nn * (nn * nn))) by
    (apply Rmult_le_pos; [nra|]; nra).
  assert (Q0 : 0 <= 3 * Q2R pl * (nn * nn)) by (apply Rmult_le_pos; nra).
  assert (HP : Q2R (2 * pl * pl * (nQ n * nQ n * (nQ n * nQ n)) * powQ x (2 * k) * fst e9x * fst Ey)
               <= 2 * PI ^ 2 * nn ^ 4 * t ^ (2 * k) * exp (9 * t) * E n t
               <= Q2R (2 * ph * ph * (nQ n * nQ n * (nQ n * nQ n)) * powQ y (2 * k) * snd e9y * snd Ex)).
  { rewrite !Q2R_mult, !Q2R_powQ, !Q2R_nQ. fold nn.
    replace (Q2R 2) with 2 by (unfold Q2R; simpl; field).
    split.
    - apply mono4'; lra.
    - apply mono4'; try lra; apply (Rle_trans _ (Q2R x ^ (2 * k))); lra. }
  assert (HQ : Q2R (3 * pl * (nQ n * nQ n) * powQ x (2 * k) * fst e5x * fst Ey)
               <= 3 * PI * nn ^ 2 * t ^ (2 * k) * exp (5 * t) * E n t
               <= Q2R (3 * ph * (nQ n * nQ n) * powQ y (2 * k) * snd e5y * snd Ex)).
  { rewrite !Q2R_mult, !Q2R_powQ, !Q2R_nQ. fold nn.
    replace (Q2R 3) with 3 by (unfold Q2R; simpl; field).
    split.
    - apply mono4'; lra.
    - apply mono4'; try lra; apply (Rle_trans _ (Q2R x ^ (2 * k))); lra. }
  pose proof (rdn_le RP (2 * pl * pl * (nQ n * nQ n * (nQ n * nQ n)) * powQ x (2 * k) * fst e9x * fst Ey
                        - 3 * ph * (nQ n * nQ n) * powQ y (2 * k) * snd e5y * snd Ex)) as R1.
  pose proof (rup_ge RP (2 * ph * ph * (nQ n * nQ n * (nQ n * nQ n)) * powQ y (2 * k) * snd e9y * snd Ex
                        - 3 * pl * (nQ n * nQ n) * powQ x (2 * k) * fst e5x * fst Ey)) as R2.
  rewrite Q2R_minus in R1, R2.
  split; lra.
Qed.

Definition fk (k : nat) (t : R) : R := t ^ (2 * k) * Phi t.

Lemma cell_sound k x y t px py :
  0 <= Q2R x -> Q2R x <= t <= Q2R y -> point_ok (Q2R x) px -> point_ok (Q2R y) py ->
  Q2R (fst (cell k x y px py)) <= t ^ (2 * k) * psum (fun n => phi n t) 3
  <= Q2R (snd (cell k x y px py)).
Proof.
  intros Hx Ht Px Py.
  destruct px as [[[[[ux a5] a9] x1] x2] x3]. destruct py as [[[[[uy b5] b9] y1] y2] y3].
  destruct Px as [_ [A5 [A9 [X1 [X2 X3]]]]]. destruct Py as [_ [B5 [B9 [Y1 [Y2 Y3]]]]].
  unfold cell.
  pose proof (nterm_sound k 1 x y t a5 a9 b5 b9 x1 y1 ltac:(lia) Hx Ht A5 A9 B5 B9 X1 Y1) as N1.
  pose proof (nterm_sound k 2 x y t a5 a9 b5 b9 x2 y2 ltac:(lia) Hx Ht A5 A9 B5 B9 X2 Y2) as N2.
  pose proof (nterm_sound k 3 x y t a5 a9 b5 b9 x3 y3 ltac:(lia) Hx Ht A5 A9 B5 B9 X3 Y3) as N3.
  destruct (nterm k 1 x y a5 a9 b5 b9 x1 y1) as [l1 h1].
  destruct (nterm k 2 x y a5 a9 b5 b9 x2 y2) as [l2 h2].
  destruct (nterm k 3 x y a5 a9 b5 b9 x3 y3) as [l3 h3].
  cbn [fst snd] in *. rewrite !Q2R_Qred, !Q2R_plus.
  simpl psum. lra.
Qed.

Lemma Rm_sound r k t :
  Rm_q = Some r -> 0 <= t <= 1 ->
  Rabs (t ^ (2 * k) * (Phi t - psum (fun n => phi n t) 3)) <= Q2R r.
Proof.
  unfold Rm_q.
  destruct (exp_encl 9 10 8 200) as [[l9 e9]|] eqn:E9; [|discriminate].
  destruct (exp_encl 5 10 8 200) as [[l5 e5]|] eqn:E5; [|discriminate].
  destruct (exp_encl (- (pl * 16)) 10 8 200) as [[lE Eh]|] eqn:EE; [|discriminate].
  intros H Ht; injection H as <-.
  apply exp_encl_sound in E9, E5, EE.
  replace (Q2R 9) with 9 in E9 by (unfold Q2R; simpl; field).
  replace (Q2R 5) with 5 in E5 by (unfold Q2R; simpl; field).
  rewrite Q2R_opp, Q2R_mult in EE. replace (Q2R 16) with 16 in EE by (unfold Q2R; simpl; field).
  pose proof (Phi_remainder t 3 (proj1 Ht)) as HR.
  pose proof Q2R_pl. pose proof Q2R_ph. pose proof PI_gt_3.
  rewrite Rabs_mult, <- RPow_abs.
  assert (Tk : Rabs t ^ (2 * k) <= 1).
  { rewrite Rabs_right by lra. rewrite <- (pow1 (2 * k)). apply pow_le_mono; lra. }
  assert (Tk0 : 0 <= Rabs t ^ (2 * k)) by (apply pow_le, Rabs_pos).
  (* bound amaj 4 t *)
  assert (HA : Acoef t <= 2 * Q2R ph * Q2R ph * Q2R e9 + 3 * Q2R ph * Q2R e5).
  { unfold Acoef.
    assert (exp (9 * t) <= exp 9) by (apply exp_le_mono; lra).
    assert (exp (5 * t) <= exp 5) by (apply exp_le_mono; lra).
    pose proof (exp_pos (9 * t)). pose proof (exp_pos (5 * t)).
    assert (PI ^ 2 <= Q2R ph * Q2R ph) by (simpl; nra).
    assert (0 < PI ^ 2) by (apply pow_lt; lra).
    assert (PI ^ 2 * exp (9 * t) <= Q2R ph * Q2R ph * Q2R e9) by (apply Rmult_le_compat; lra).
    assert (PI * exp (5 * t) <= Q2R ph * Q2R e5) by (apply Rmult_le_compat; lra).
    lra. }
  assert (HE : exp (- (PI * INR 4 ^ 2 * exp (4 * t))) <= Q2R Eh).
  { eapply Rle_trans; [|apply EE]. apply exp_le_mono.
    assert (1 <= exp (4 * t)) by (rewrite <- exp_0; apply exp_le_mono; lra).
    replace (INR 4 ^ 2) with 16 by (simpl; ring). nra. }
  assert (Ham : amaj 4 t <= (2 * Q2R ph * Q2R ph * Q2R e9 + 3 * Q2R ph * Q2R e5) * 256 * Q2R Eh).
  { unfold amaj. replace (INR 4 ^ 4) with 256 by (simpl; ring).
    pose proof (Acoef_pos t). pose proof (exp_pos (- (PI * INR 4 ^ 2 * exp (4 * t)))).
    apply Rmult_le_compat; [lra|lra|lra|exact HE]. }
  rewrite !Q2R_mult. replace (Q2R (10 # 9)) with (/ (1 - / 10)) by (unfold Q2R; simpl; field).
  replace (Q2R 2) with 2 by (unfold Q2R; simpl; field).
  replace (Q2R 3) with 3 by (unfold Q2R; simpl; field).
  replace (Q2R 256) with 256 by (unfold Q2R; simpl; field).
  rewrite !Q2R_plus, !Q2R_mult.
  replace (Q2R 2) with 2 by (unfold Q2R; simpl; field).
  replace (Q2R 3) with 3 by (unfold Q2R; simpl; field).
  assert (0 < / (1 - / 10)) by (apply Rinv_0_lt_compat; lra).
  assert (B : Rabs (Phi t - psum (fun n => phi n t) 3)
              <= / (1 - / 10) * ((2 * Q2R ph * Q2R ph * Q2R e9 + 3 * Q2R ph * Q2R e5) * 256 * Q2R Eh)).
  { eapply Rle_trans; [exact HR|]. apply Rmult_le_compat_l; lra. }
  pose proof (Rabs_pos (Phi t - psum (fun n => phi n t) 3)).
  replace (/ (1 - / 10) * (2 * Q2R ph * Q2R ph * Q2R e9 + 3 * Q2R ph * Q2R e5) * 256 * Q2R Eh)
    with (/ (1 - / 10) * ((2 * Q2R ph * Q2R ph * Q2R e9 + 3 * Q2R ph * Q2R e5) * 256 * Q2R Eh)) by ring.
  rewrite <- (Rmult_1_l (/ (1 - / 10) * _)).
  apply Rmult_le_compat; lra.
Qed.

Lemma RInt_point_zero f a I : RInt f a a I -> I = 0.
Proof.
  intros H. destruct (RInt_bounded f a a I H) as [M HM].
  pose proof (RInt_abs_bound f a a I M H HM). replace (a - a) with 0 in H0 by ring.
  rewrite Rmult_0_r in H0. pose proof (Rabs_pos I). apply abs_le_elim in H0. lra.
Qed.

Theorem gsum_sound k r c : forall x h px L U I,
  (forall t, 0 <= t <= 1 -> Rabs (t ^ (2 * k) * (Phi t - psum (fun n => phi n t) 3)) <= Q2R r) ->
  0 <= Q2R x -> 0 < Q2R h -> Q2R x + INR c * Q2R h <= 1 -> point_ok (Q2R x) px ->
  gsum k r c x h px = Some (L, U) ->
  RInt (fk k) (Q2R x) (Q2R x + INR c * Q2R h) I ->
  Q2R L <= I <= Q2R U.
Proof.
  induction c as [|c IH]; intros x h px L U I Hr Hx Hh Hend Px Hg HI.
  - simpl in Hg. injection Hg as <- <-. rewrite Q2R_0.
    replace (Q2R x + INR 0 * Q2R h) with (Q2R x) in HI by (simpl; ring).
    apply RInt_point_zero in HI. lra.
  - cbn [gsum] in Hg.
    set (y := Qred (x + h)) in Hg.
    assert (Hy : Q2R y = Q2R x + Q2R h) by (unfold y; rewrite Q2R_Qred, Q2R_plus; reflexivity).
    destruct (point y) as [py|] eqn:Ep; [|discriminate].
    pose proof (cell_sound k x y) as Hcell.
    destruct (cell k x y px py) as [l u] eqn:Ec.
    destruct (gsum k r c y h py) as [[L' U']|] eqn:Eg; [|discriminate].
    assert (EL : Qred ((l - r) * h + L')%Q = L) by (injection Hg; intros; assumption).
    assert (EU : Qred ((u + r) * h + U')%Q = U) by (injection Hg; intros; assumption).
    rewrite <- EL, <- EU, (Q2R_Qred ((l - r) * h + L')%Q), (Q2R_Qred ((u + r) * h + U')%Q).
    rewrite !Q2R_plus, !Q2R_mult, Q2R_minus, Q2R_plus.
    apply point_sound in Ep.
    rewrite S_INR in Hend, HI.
    pose proof (pos_INR c).
    set (e := Q2R x + (INR c + 1) * Q2R h) in *.
    destruct (moment_RInt k (Q2R x) (Q2R y) ltac:(lra) ltac:(lra)) as [I1 H1].
    destruct (moment_RInt k (Q2R y) e ltac:(lra) ltac:(unfold e; nra)) as [I2 H2].
    destruct (RInt_bounded _ _ _ _ HI) as [M HM].
    pose proof (RInt_chasles (fk k) (Q2R x) (Q2R y) e M I1 I2 HM H1 H2) as H12.
    rewrite (RInt_unique _ _ _ _ _ HI H12).
    (* the cell *)
    assert (Cb : forall t, Q2R x <= t <= Q2R y ->
                 Q2R l - Q2R r <= fk k t <= Q2R u + Q2R r).
    { intros t Ht. specialize (Hcell t px py Hx Ht Px Ep). rewrite Ec in Hcell. cbn [fst snd] in Hcell.
      pose proof (Hr t ltac:(unfold e in *; nra)) as Hrt. apply abs_le_elim in Hrt.
      unfold fk. lra. }
    pose proof (RInt_le _ _ _ _ _ _ (RInt_const (Q2R l - Q2R r) (Q2R x) (Q2R y) ltac:(lra)) H1
                  (fun t Ht => proj1 (Cb t Ht))) as Lo.
    pose proof (RInt_le _ _ _ _ _ _ H1 (RInt_const (Q2R u + Q2R r) (Q2R x) (Q2R y) ltac:(lra))
                  (fun t Ht => proj2 (Cb t Ht))) as Hi.
    replace (Q2R y - Q2R x) with (Q2R h) in Lo, Hi by lra.
    (* the rest *)
    assert (He : e = Q2R y + INR c * Q2R h) by (unfold e; rewrite Hy; ring).
    rewrite He in H2.
    pose proof (IH y h py L' U' I2 Hr ltac:(lra) Hh ltac:(rewrite <- He; unfold e; lra) Ep Eg H2).
    lra.
Qed.

Theorem moment_encl_sound k c L U I :
  (1 <= c)%nat -> moment_encl k c = Some (L, U) ->
  RInt (fk k) 0 1 I -> Q2R L <= I <= Q2R U.
Proof.
  intros Hc. unfold moment_encl.
  destruct Rm_q as [r|] eqn:Er; [|discriminate].
  destruct (point 0) as [p0|] eqn:E0; [|discriminate].
  intros Hg HI.
  set (h := (/ inject_Z (Z.of_nat c))%Q) in Hg.
  assert (Hcpos : 0 < INR c) by (apply (lt_INR 0); lia).
  assert (Hh : Q2R h = / INR c).
  { unfold h. rewrite Q2R_inv.
    - rewrite Q2R_inject_Z, <- INR_IZR_INZ. reflexivity.
    - intros Z. apply Qeq_eqR in Z. rewrite Q2R_inject_Z, <- INR_IZR_INZ, Q2R_0 in Z. lra. }
  assert (Hend : Q2R 0 + INR c * Q2R h = 1) by (rewrite Q2R_0, Hh; field; lra).
  apply (gsum_sound k r c 0 h p0 L U I).
  - intros t Ht. apply (Rm_sound r k t Er Ht).
  - rewrite Q2R_0. lra.
  - rewrite Hh. apply Rinv_0_lt_compat. exact Hcpos.
  - lra.
  - apply point_sound, E0.
  - exact Hg.
  - rewrite Hend, Q2R_0. exact HI.
Qed.

(* A5b HEADLINE: the checker. *)
Theorem moment_check_sound k c Lq Hq :
  (1 <= c)%nat -> moment_check k c Lq Hq = true ->
  exists I, RInt (fun t => t ^ (2 * k) * Phi t) 0 1 I /\ Q2R Lq <= I <= Q2R Hq.
Proof.
  intros Hc. unfold moment_check.
  destruct (moment_encl k c) as [[lo hi]|] eqn:Em; [|discriminate].
  intros C. apply andb_prop in C as [C1 C2].
  apply Qle_bool_R in C1. apply Qle_bool_R in C2.
  destruct (moment_RInt k 0 1 ltac:(lra) ltac:(lra)) as [I HI].
  exists I. split; [exact HI|].
  pose proof (moment_encl_sound k c lo hi I Hc Em HI). lra.
Qed.

(* ------------------------------------------------------------------ *)
(* Instance: the finite part of m_0, 64 cells.                         *)

Theorem m0_finite_encl :
  exists I, RInt (fun t => t ^ (2 * 0) * Phi t) 0 1 I /\ 37 / 1000 <= I <= 9 / 100.
Proof.
  destruct (moment_check_sound 0 64 (37 # 1000) (9 # 100) ltac:(lia)
              ltac:(vm_compute; reflexivity)) as [I [HI HB]].
  exists I. split; [exact HI|].
  unfold Q2R in HB; simpl in HB. lra.
Qed.

Print Assumptions moment_check_sound.
Print Assumptions m0_finite_encl.
