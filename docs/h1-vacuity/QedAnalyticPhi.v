(* QedAnalyticPhi.v -- qedanalytic rung A3: the kernel Phi, its truncation,
   and the summed majorant that closes the moment tails.

   Layer `qedanalytic` of the qed chain
       qedinterval -> qedpoly -> qedroots -> qedanalytic -> qedjensen.

     phi_n(t) = (2 pi^2 n^4 e^(9t) - 3 pi n^2 e^(5t)) exp(-pi n^2 e^(4t))
     Phi(t)   = sum_(n >= 1) phi_n(t)                      (t >= 0)

   1. Domination: |phi_n t| <= amaj n t = A(t) n^4 exp(-pi n^2 e^(4t)),
      A(t) = 2 pi^2 e^(9t) + 3 pi e^(5t)                     (`phi_abs`).
   2. Ratio: for t >= 0, n >= 1, amaj (n+1) t <= amaj n t / 10
      ((n+1)^4 <= 16 n^4, exp(-3 pi e^(4t)) <= exp(-9) <= 1/172, using only
      pi > 3 and the series bound e^9 >= 172)               (`amaj_ratio`).
   3. Geometric tail, hence Cauchy, hence `Phi` as a real function via
      Stdlib's `R_complete` (allowlist-clean).  `Phi` is defined on
      [0, oo) only (it is 0 for t < 0; Xi only uses t >= 0).
   4. Truncation remainder: |Phi t - Phi_N t| <= (10/9) amaj (N+1) t
                                                            (`Phi_remainder`).
   5. Summed majorant: |Phi t| <= Cphi e^(9t) exp(-pi e^(4t)),
      Cphi = (10/9)(2 pi^2 + 3 pi) <= 33                    (`Phi_majorant`).
   6. Moment tails (A4 closed for Phi itself): if the improper integral of
      t^(2k) Phi(t) over [T, oo) exists, it is bounded by
      Cphi * term k 9 pi T / lam_of k 9 pi T                (`moment_tail`);
      instance T = 1, k = 2: <= 2e-72                       (`moment_tail_instance`).

   Existence of the improper integral itself is still a hypothesis
   (RIntInf); it needs local integrability of Phi on [0, X] (rung A5/A6).

   Probe lane (docs/h1-vacuity/); not in _CoqProject.full.
   Compile: see docs/attacks/2026-12-02-qedanalytic-a0-a6.md, then
     rocq c -Q theories NTS.Proofs -Q docs/h1-vacuity QedProbe docs/h1-vacuity/QedAnalyticPhi.v

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted; not yet human-reviewed.
     Assisted-by: Claude
*)
From Stdlib Require Import Reals QArith Qreals Lra Lia.
From NTS.Proofs Require Import ExpSeriesClean TaggedIntegral.
From QedProbe Require Import QedAnalyticTail.
From QedProbe Require QedAnalyticPi.

Local Open Scope R_scope.

Definition phi (n : nat) (t : R) : R :=
  (2 * PI ^ 2 * INR n ^ 4 * exp (9 * t) - 3 * PI * INR n ^ 2 * exp (5 * t))
  * exp (- (PI * INR n ^ 2 * exp (4 * t))).

Definition Acoef (t : R) : R := 2 * PI ^ 2 * exp (9 * t) + 3 * PI * exp (5 * t).

Definition amaj (n : nat) (t : R) : R :=
  Acoef t * INR n ^ 4 * exp (- (PI * INR n ^ 2 * exp (4 * t))).

(* sum_(n = 1)^N f n *)
Fixpoint psum (f : nat -> R) (N : nat) : R :=
  match N with O => 0 | S N' => psum f N' + f (S N') end.

Lemma PI_gt_3 : 3 < PI.
Proof.
  destruct QedAnalyticPi.PI_encl as [H _]. unfold Q2R in H; simpl in H. lra.
Qed.

Lemma Acoef_pos t : 0 < Acoef t.
Proof.
  unfold Acoef. pose proof PI_gt_3. pose proof (exp_pos (9 * t)). pose proof (exp_pos (5 * t)).
  assert (0 < PI ^ 2) by (apply pow_lt; lra). nra.
Qed.

Lemma amaj_nonneg n t : 0 <= amaj n t.
Proof.
  unfold amaj. pose proof (Acoef_pos t). pose proof (exp_pos (- (PI * INR n ^ 2 * exp (4 * t)))).
  pose proof (pow_le (INR n) 4 (pos_INR n)).
  apply Rmult_le_pos; [apply Rmult_le_pos|]; lra.
Qed.

(* 1. Domination. *)
Lemma phi_abs n t : (1 <= n)%nat -> Rabs (phi n t) <= amaj n t.
Proof.
  intros Hn. unfold phi, amaj, Acoef.
  pose proof PI_gt_3. pose proof (exp_pos (9 * t)). pose proof (exp_pos (5 * t)).
  set (E := exp (- (PI * INR n ^ 2 * exp (4 * t)))).
  assert (HE : 0 < E) by apply exp_pos.
  assert (Hx : 1 <= INR n) by (apply (le_INR 1); exact Hn).
  assert (H2 : INR n ^ 2 <= INR n ^ 4).
  { replace (INR n ^ 4) with (INR n ^ 2 * INR n ^ 2) by ring.
    assert (1 <= INR n ^ 2) by nra. nra. }
  assert (0 <= INR n ^ 2) by nra.
  assert (0 < PI ^ 2) by (apply pow_lt; lra).
  set (X := 2 * PI ^ 2 * INR n ^ 4 * exp (9 * t)).
  set (Y := 3 * PI * INR n ^ 2 * exp (5 * t)).
  assert (HX : 0 <= X) by (unfold X; apply Rmult_le_pos; [apply Rmult_le_pos|]; nra).
  assert (HY : 0 <= Y) by (unfold Y; apply Rmult_le_pos; [apply Rmult_le_pos|]; nra).
  assert (HY' : Y <= 3 * PI * exp (5 * t) * INR n ^ 4).
  { unfold Y. replace (3 * PI * INR n ^ 2 * exp (5 * t)) with (3 * PI * exp (5 * t) * INR n ^ 2) by ring.
    apply Rmult_le_compat_l; [nra|exact H2]. }
  rewrite Rabs_mult, (Rabs_right E) by lra.
  replace ((2 * PI ^ 2 * exp (9 * t) + 3 * PI * exp (5 * t)) * INR n ^ 4 * E)
    with ((X + 3 * PI * exp (5 * t) * INR n ^ 4) * E) by (unfold X; ring).
  apply Rmult_le_compat_r; [lra|].
  apply abs_le_intro; lra.
Qed.

(* 2. Ratio. *)
Lemma exp9_ge : 172 <= exp 9.
Proof.
  pose proof (E1_le_exp 9 3 ltac:(lra)) as H. unfold E1 in H. simpl in H.
  match type of H with ?L <= _ => replace L with 172 in H by field end.
  exact H.
Qed.

Lemma expm3pi_le : exp (- (3 * PI)) <= / 172.
Proof.
  pose proof PI_gt_3. pose proof exp9_ge.
  assert (exp 9 <= exp (3 * PI)) by (apply exp_le_mono; lra).
  rewrite exp_Ropp. apply Rinv_le_contravar; lra.
Qed.

Lemma amaj_ratio n t : (1 <= n)%nat -> 0 <= t -> amaj (S n) t <= / 10 * amaj n t.
Proof.
  intros Hn Ht. unfold amaj. rewrite S_INR.
  set (x := INR n). set (u := exp (4 * t)).
  assert (Hx : 1 <= x) by (unfold x; apply (le_INR 1); exact Hn).
  assert (Hu : 1 <= u).
  { unfold u. rewrite <- exp_0. apply exp_le_mono. lra. }
  pose proof PI_gt_3. pose proof (Acoef_pos t). pose proof expm3pi_le.
  set (En := exp (- (PI * x ^ 2 * u))).
  assert (HEn : 0 < En) by apply exp_pos.
  assert (Hsplit : exp (- (PI * (x + 1) ^ 2 * u)) = En * exp (- (PI * (2 * x + 1) * u))).
  { unfold En. rewrite <- exp_plus. f_equal. ring. }
  assert (Hd : exp (- (PI * (2 * x + 1) * u)) <= / 172).
  { eapply Rle_trans; [|exact H1]. apply exp_le_mono.
    assert (3 <= (2 * x + 1) * u) by nra. nra. }
  assert (Hp : (x + 1) ^ 4 <= 16 * x ^ 4).
  { replace (16 * x ^ 4) with ((2 * x) ^ 4) by ring. apply pow_le_mono; lra. }
  rewrite Hsplit.
  pose proof (exp_pos (- (PI * (2 * x + 1) * u))).
  assert (0 <= x ^ 4) by (apply pow_le; lra).
  set (A := Acoef t) in *. set (D := exp (- (PI * (2 * x + 1) * u))) in *.
  replace (A * (x + 1) ^ 4 * (En * D)) with ((A * En) * ((x + 1) ^ 4 * D)) by ring.
  replace (/ 10 * (A * x ^ 4 * En)) with ((A * En) * (/ 10 * x ^ 4)) by ring.
  apply Rmult_le_compat_l; [nra|].
  apply (Rle_trans _ (16 * x ^ 4 * / 172)); [apply Rmult_le_compat; nra|].
  lra.
Qed.

(* 3. Geometric tail (generic). *)
Lemma geo_tail (a : nat -> R) q N j :
  0 <= q < 1 ->
  (forall n, (1 <= n)%nat -> 0 <= a n /\ a (S n) <= q * a n) ->
  psum a (j + N) - psum a N + a (S (j + N)) / (1 - q) <= a (S N) / (1 - q).
Proof.
  intros Hq Ha. induction j as [|j IH]; simpl; [lra|].
  destruct (Ha (S (j + N)) ltac:(lia)) as [H0 H1].
  assert (H2 : a (S (S (j + N))) / (1 - q) <= q * a (S (j + N)) / (1 - q)).
  { unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra|exact H1]. }
  assert (H3 : q * a (S (j + N)) / (1 - q) = a (S (j + N)) / (1 - q) - a (S (j + N)))
    by (field; lra).
  lra.
Qed.

Lemma psum_diff_abs (f g : nat -> R) N j :
  (forall n, (1 <= n)%nat -> Rabs (f n) <= g n) ->
  Rabs (psum f (j + N) - psum f N) <= psum g (j + N) - psum g N.
Proof.
  intros H. induction j as [|j IH]; simpl.
  - replace (psum f N - psum f N) with 0 by ring. rewrite Rabs_R0. lra.
  - replace (psum f (j + N) + f (S (j + N)) - psum f N)
      with ((psum f (j + N) - psum f N) + f (S (j + N))) by ring.
    eapply Rle_trans; [apply Rabs_triang|].
    pose proof (H (S (j + N)) ltac:(lia)). lra.
Qed.

Lemma amaj_geo n t : 0 <= t -> amaj (S n) t <= (/ 10) ^ n * amaj 1 t.
Proof.
  intros Ht. induction n as [|n IH]; simpl; [lra|].
  pose proof (amaj_ratio (S n) t ltac:(lia) Ht).
  assert (0 <= / 10) by lra. nra.
Qed.

Lemma phi_tail t N j :
  0 <= t ->
  Rabs (psum (fun n => phi n t) (j + N) - psum (fun n => phi n t) N)
  <= / (1 - / 10) * amaj (S N) t.
Proof.
  intros Ht.
  eapply Rle_trans; [apply (psum_diff_abs _ (fun n => amaj n t)); intros n Hn; now apply phi_abs|].
  pose proof (geo_tail (fun n => amaj n t) (/ 10) N j ltac:(lra)
                (fun n Hn => conj (amaj_nonneg n t) (amaj_ratio n t Hn Ht))) as G.
  simpl in G. pose proof (amaj_nonneg (S (j + N)) t).
  assert (0 <= amaj (S (j + N)) t / (1 - / 10)).
  { unfold Rdiv. apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]. }
  unfold Rdiv in *. lra.
Qed.

Lemma Phi_cauchy t : 0 <= t -> Cauchy_crit (fun N => psum (fun n => phi n t) N).
Proof.
  intros Ht eps He.
  set (B := / (1 - / 10) * amaj 1 t).
  assert (HB : 0 <= B).
  { unfold B. pose proof (amaj_nonneg 1 t). apply Rmult_le_pos; [|lra].
    left; apply Rinv_0_lt_compat; lra. }
  destruct (pow_lt_1_zero (/ 10) ltac:(rewrite Rabs_right; lra) (eps / (2 * (B + 1))))
    as [N HN].
  { apply Rdiv_lt_0_compat; lra. }
  exists N. intros n m Hn Hm. unfold R_dist.
  assert (Hk : forall p, (N <= p)%nat ->
            Rabs (psum (fun n => phi n t) p - psum (fun n => phi n t) N) < eps / 2).
  { intros p Hp. replace p with ((p - N) + N)%nat by lia.
    eapply Rle_lt_trans; [apply phi_tail; exact Ht|].
    pose proof (amaj_geo N t Ht).
    specialize (HN N (le_n N)). rewrite Rabs_right in HN by (apply Rle_ge, pow_le; lra).
    assert (0 < / (1 - / 10)) by (apply Rinv_0_lt_compat; lra).
    apply (Rle_lt_trans _ (/ (1 - / 10) * ((/ 10) ^ N * amaj 1 t))).
    - apply Rmult_le_compat_l; lra.
    - replace (/ (1 - / 10) * ((/ 10) ^ N * amaj 1 t)) with ((/ 10) ^ N * B) by (unfold B; ring).
      assert (Hlt : (/ 10) ^ N * B <= eps / (2 * (B + 1)) * B).
      { apply Rmult_le_compat_r; lra. }
      assert (eps / (2 * (B + 1)) * B < eps / 2).
      { unfold Rdiv. rewrite Rinv_mult.
        assert (0 < / (B + 1)) by (apply Rinv_0_lt_compat; lra).
        assert (B * / (B + 1) < 1).
        { apply (Rmult_lt_reg_r (B + 1)); [lra|].
          rewrite Rmult_assoc, Rinv_l by lra. lra. }
        nra. }
      lra. }
  pose proof (Hk n Hn). pose proof (Hk m Hm).
  apply abs_lt_elim in H, H0. apply abs_lt_intro; lra.
Qed.

(* THE KERNEL, on [0, oo). *)
Definition Phi (t : R) : R :=
  match Rle_lt_dec 0 t with
  | left H => proj1_sig (R_complete _ (Phi_cauchy t H))
  | right _ => 0
  end.

Lemma Phi_cv t : 0 <= t -> Un_cv (fun N => psum (fun n => phi n t) N) (Phi t).
Proof.
  intros Ht. unfold Phi. destruct (Rle_lt_dec 0 t) as [H|H]; [|lra].
  apply (proj2_sig (R_complete _ (Phi_cauchy t H))).
Qed.

Lemma Un_cv_shift (U : nat -> R) l N : Un_cv U l -> Un_cv (fun j => U (j + N)%nat) l.
Proof.
  intros H e He. destruct (H e He) as [N0 HN0]. exists N0. intros n Hn. apply HN0. lia.
Qed.

(* 4. A3 HEADLINE: truncation remainder. *)
Theorem Phi_remainder t N :
  0 <= t ->
  Rabs (Phi t - psum (fun n => phi n t) N) <= / (1 - / 10) * amaj (S N) t.
Proof.
  intros Ht. set (U := fun M => psum (fun n => phi n t) M).
  set (B := / (1 - / 10) * amaj (S N) t).
  pose proof (Un_cv_shift U (Phi t) N (Phi_cv t Ht)) as Hcv.
  assert (Hb : forall j, Rabs (U (j + N)%nat - U N) <= B) by (intros j; apply phi_tail, Ht).
  apply abs_le_intro.
  - assert (L : - B + U N <= Phi t).
    { apply (@Rle_cv_lim (fun _ => - B + U N) (fun j => U (j + N)%nat) _ _); [|apply Un_cv_const|exact Hcv].
      intros j. pose proof (abs_le_elim _ _ (Hb j)). lra. }
    lra.
  - assert (L : Phi t <= B + U N).
    { apply (@Rle_cv_lim (fun j => U (j + N)%nat) (fun _ => B + U N) _ _); [|exact Hcv|apply Un_cv_const].
      intros j. pose proof (abs_le_elim _ _ (Hb j)). lra. }
    lra.
Qed.

(* 5. Summed majorant. *)
Definition Cphi : R := / (1 - / 10) * (2 * PI ^ 2 + 3 * PI).

Theorem Phi_majorant t :
  0 <= t -> Rabs (Phi t) <= Cphi * (exp (9 * t) * exp (- (PI * exp (4 * t)))).
Proof.
  intros Ht. pose proof (Phi_remainder t 0 Ht) as H. simpl psum in H.
  rewrite Rminus_0_r in H. eapply Rle_trans; [exact H|].
  assert (Ha : amaj 1 t = Acoef t * exp (- (PI * exp (4 * t)))).
  { unfold amaj. change (INR 1) with 1. rewrite !pow1.
    replace (PI * 1 * exp (4 * t)) with (PI * exp (4 * t)) by ring. ring. }
  rewrite Ha. unfold Acoef, Cphi.
  pose proof PI_gt_3.
  assert (H5 : exp (5 * t) <= exp (9 * t)) by (apply exp_le_mono; lra).
  pose proof (exp_pos (- (PI * exp (4 * t)))). pose proof (exp_pos (5 * t)).
  assert (0 < / (1 - / 10)) by (apply Rinv_0_lt_compat; lra).
  assert (0 < PI ^ 2) by (apply pow_lt; lra).
  set (E := exp (- (PI * exp (4 * t)))) in *.
  replace (/ (1 - / 10) * (2 * PI ^ 2 + 3 * PI) * (exp (9 * t) * E))
    with (/ (1 - / 10) * ((2 * PI ^ 2 * exp (9 * t) + 3 * PI * exp (9 * t)) * E)) by ring.
  apply Rmult_le_compat_l; [lra|]. apply Rmult_le_compat_r; [lra|].
  assert (3 * PI * exp (5 * t) <= 3 * PI * exp (9 * t)) by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

Lemma Cphi_le_33 : Cphi <= 33.
Proof.
  unfold Cphi. destruct QedAnalyticPi.PI_encl as [Hl Hh].
  unfold Q2R in Hl, Hh; simpl in Hl, Hh.
  assert (Hp : PI <= 315 / 100) by lra.
  assert (Hp2 : PI ^ 2 <= (315 / 100) ^ 2) by (apply pow_le_mono; lra).
  replace (/ (1 - / 10)) with (10 / 9) by field. simpl in Hp2. lra.
Qed.

Lemma Cphi_pos : 0 < Cphi.
Proof.
  unfold Cphi. pose proof PI_gt_3. assert (0 < PI ^ 2) by (apply pow_lt; lra).
  assert (0 < / (1 - / 10)) by (apply Rinv_0_lt_compat; lra). nra.
Qed.

(* 6. Moment tails of Phi itself. *)
Theorem moment_tail k T I :
  0 < T -> 0 < lam_of k 9 PI T ->
  RIntInf (fun t => t ^ (2 * k) * Phi t) T I ->
  Rabs I <= Cphi * term k 9 PI T / lam_of k 9 PI T.
Proof.
  intros HT Hl HI. pose proof PI_gt_3.
  apply (tail_term _ T I Cphi k 9 PI HT ltac:(lra) ltac:(lra) Hl HI).
  intros t Ht. unfold term. rewrite Rabs_mult.
  rewrite (Rabs_right (t ^ (2 * k))) by (apply Rle_ge, pow_le; lra).
  pose proof (Phi_majorant t ltac:(lra)) as HM.
  pose proof (pow_le t (2 * k) ltac:(lra)).
  replace (Cphi * (t ^ (2 * k) * exp (9 * t) * exp (- (PI * exp (4 * t)))))
    with (t ^ (2 * k) * (Cphi * (exp (9 * t) * exp (- (PI * exp (4 * t)))))) by ring.
  apply Rmult_le_compat_l; assumption.
Qed.

(* Instance: |int_1^oo t^4 Phi(t) dt| <= 2e-72, via A4's `tail_instance`. *)
Theorem moment_tail_instance I :
  RIntInf (fun t => t ^ (2 * 2) * Phi t) 1 I ->
  Rabs I <= 2 / 10 ^ 72.
Proof.
  intros HI. pose proof Cphi_pos as Hc. pose proof Cphi_le_33.
  pose proof (RIntInf_scal (/ Cphi) _ 1 I HI) as HS.
  pose proof (tail_instance _ _ HS) as HT.
  assert (Hq : Q2R tail_hi = 4 / 10 ^ 74).
  { unfold tail_hi, Q2R. cbn [Qnum Qden].
    replace (Z.pos (10 ^ 74)) with (10 ^ Z.of_nat 74)%Z by (vm_compute; reflexivity).
    rewrite <- pow_IZR. reflexivity. }
  rewrite Hq in HT.
  assert (Hd : forall t, 1 <= t -> Rabs (/ Cphi * (t ^ (2 * 2) * Phi t)) <= term 2 9 PI t).
  { intros t Ht. rewrite Rabs_mult, Rabs_right by (left; apply Rinv_0_lt_compat; lra).
    rewrite Rabs_mult, (Rabs_right (t ^ (2 * 2))) by (apply Rle_ge, pow_le; lra).
    pose proof (Phi_majorant t ltac:(lra)) as HM. unfold term.
    pose proof (pow_le t (2 * 2) ltac:(lra)).
    apply (Rmult_le_reg_l Cphi); [lra|].
    rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l by lra.
    replace (Cphi * (t ^ (2 * 2) * exp (9 * t) * exp (- (PI * exp (4 * t)))))
      with (t ^ (2 * 2) * (Cphi * (exp (9 * t) * exp (- (PI * exp (4 * t)))))) by ring.
    apply Rmult_le_compat_l; assumption. }
  specialize (HT Hd).
  rewrite Rabs_mult, Rabs_right in HT by (left; apply Rinv_0_lt_compat; lra).
  set (z := 10 ^ 72) in *.
  assert (Hz : 0 < z) by (unfold z; apply pow_lt; lra).
  assert (E74 : 10 ^ 74 = 100 * z) by (unfold z; ring).
  rewrite E74 in HT.
  assert (HI' : Rabs I <= Cphi * (4 / (100 * z))).
  { apply (Rmult_le_reg_l (/ Cphi)); [apply Rinv_0_lt_compat; lra|].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra. exact HT. }
  assert (H4 : 0 < 4 / (100 * z)) by (apply Rdiv_lt_0_compat; lra).
  assert (Cphi * (4 / (100 * z)) <= 33 * (4 / (100 * z))) by (apply Rmult_le_compat_r; lra).
  assert (E : 33 * (4 / (100 * z)) <= 2 / z).
  { unfold Rdiv. rewrite Rinv_mult.
    assert (0 < / z) by (apply Rinv_0_lt_compat; lra). nra. }
  lra.
Qed.

Print Assumptions Phi_remainder.
Print Assumptions Phi_majorant.
Print Assumptions moment_tail.
Print Assumptions moment_tail_instance.
