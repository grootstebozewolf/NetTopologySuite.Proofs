(* QedAnalyticBoxMap.v -- qedanalytic rung A0: rational boxes under exact
   rational linear maps.

   Layer `qedanalytic` of the qed chain
       qedinterval -> qedpoly -> qedroots -> qedanalytic -> qedjensen.

   If a real vector p lies in a rational box b, then for every exact
   rational matrix M (rows = lists of Q), the real vector M p lies in the
   rational box `imap M b`.  This is the last step before `box_cert`:
   enclosures of the moments m_k become enclosures of the J^{d,n}
   coefficients, which are fixed rational combinations (binomial weights
   times factorial ratios) of them.

   Rows and the vector are paired positionally; surplus entries on either
   side are ignored by both `rdot` and `idot`, so soundness needs no length
   hypothesis.

   Non-vacuity: `imap` sends a well-formed box (`box_wf`) to a well-formed
   box, and the image box contains M applied to the box's lower corner.

   Headline: `imap_sound`, `imap_wf`.

   Probe lane (docs/h1-vacuity/); not in _CoqProject.full.
   Compile: rocq c -Q theories NTS.Proofs docs/h1-vacuity/QedAnalyticBoxMap.v

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted; not yet human-reviewed.
     Assisted-by: Claude
*)
From Stdlib Require Import Reals QArith Qreals Lra List.
From NTS.Proofs Require Import QedPoly QedInterval.
Import ListNotations.

Local Open Scope Q_scope.

(* Scalar times interval. *)
Definition iscale (r : Q) (lh : Q * Q) : Q * Q :=
  if Qle_bool 0 r then (r * fst lh, r * snd lh) else (r * snd lh, r * fst lh).

Fixpoint idot (r : list Q) (b : box) : Q * Q :=
  match r, b with
  | r0 :: r', lh :: b' =>
      let (l, h) := idot r' b' in
      let (sl, sh) := iscale r0 lh in (sl + l, sh + h)
  | _, _ => (0, 0)
  end.

Definition imap (M : list (list Q)) (b : box) : box := map (fun r => idot r b) M.

Local Open Scope R_scope.

Fixpoint rdot (r : list Q) (p : list R) : R :=
  match r, p with
  | r0 :: r', c :: p' => Q2R r0 * c + rdot r' p'
  | _, _ => 0
  end.

Definition rmap (M : list (list Q)) (p : list R) : list R :=
  map (fun r => rdot r p) M.

Lemma iscale_sound r lo hi c :
  Q2R lo <= c <= Q2R hi ->
  Q2R (fst (iscale r (lo, hi))) <= Q2R r * c <= Q2R (snd (iscale r (lo, hi))).
Proof.
  intros Hc. unfold iscale. simpl.
  destruct (Qle_bool 0 r) eqn:Er; simpl; rewrite !Q2R_mult.
  - apply Qle_bool_iff, Qle_Rle in Er. rewrite Q2R_0 in Er.
    split; apply Rmult_le_compat_l; lra.
  - assert (Hr : Q2R r < 0).
    { rewrite <- Q2R_0. apply Qlt_Rlt, Qnot_le_lt.
      intros Hle; apply Qle_bool_iff in Hle; congruence. }
    split; apply Rmult_le_compat_neg_l; lra.
Qed.

Lemma idot_sound p b r :
  in_box p b ->
  Q2R (fst (idot r b)) <= rdot r p <= Q2R (snd (idot r b)).
Proof.
  intros H. revert r.
  induction H as [|c [lo hi] p' b' Hc Hrest IH]; intros r.
  - destruct r; simpl; rewrite Q2R_0; lra.
  - destruct r as [|r0 r']; simpl.
    + rewrite Q2R_0; lra.
    + simpl in Hc. specialize (IH r').
      destruct (idot r' b') as [l h]. simpl in IH.
      pose proof (iscale_sound r0 lo hi c Hc) as Hs.
      destruct (iscale r0 (lo, hi)) as [sl sh]. simpl in Hs |- *.
      rewrite !Q2R_plus. lra.
Qed.

(* A0 HEADLINE: the image of a point in the box lies in the image box. *)
Theorem imap_sound M p b :
  in_box p b -> in_box (rmap M p) (imap M b).
Proof.
  intros H. unfold in_box, rmap, imap.
  induction M as [|r M' IH]; simpl; constructor; [|exact IH].
  now apply idot_sound.
Qed.

(* A box that contains some real vector is well-formed. *)
Lemma in_box_wf p b : in_box p b -> box_wf b = true.
Proof.
  induction 1 as [|c [lo hi] p' b' Hc Hrest IH]; simpl; [reflexivity|].
  rewrite IH, andb_true_r. apply Qle_bool_iff, Rle_Qle. simpl in Hc. lra.
Qed.

(* Non-vacuity: well-formed in, well-formed (hence inhabited) out. *)
Theorem imap_wf M b : box_wf b = true -> box_wf (imap M b) = true.
Proof.
  intros H. apply (in_box_wf (rmap M (map (fun lh => Q2R (fst lh)) b))).
  apply imap_sound, box_wf_inhabited, H.
Qed.

Corollary imap_inhabited M b :
  box_wf b = true -> exists q, in_box q (imap M b).
Proof. intros H. eexists. now apply box_wf_inhabited, imap_wf. Qed.

(* ------------------------------------------------------------------ *)
(* Instance: the binomial shape of a Jensen polynomial.  For d = 2 the
   coefficients of J^{2,n}(X) = sum_j C(2,j) g_{n+j} X^j are the rows
   (1,0,0), (0,2,0), (0,0,1) applied to (g_n, g_{n+1}, g_{n+2}).  The
   weights relating g_k to the moments m_k are further exact rationals
   and compose the same way; the instance only checks the plumbing on a
   sign-mixed matrix and a box of widths 1/10.                          *)

Local Open Scope Q_scope.

Definition jensen2_rows : list (list Q) := [[1;0;0]; [0;2;0]; [0;0;1]].
Definition mixed_rows   : list (list Q) := [[1;-1;0]; [-1#2;0;3]].
Definition demo_box : box := [(1, 11#10); (-1#5, -1#10); (2, 21#10)].

Definition box_eqb (a b : box) : bool :=
  Nat.eqb (length a) (length b) &&
  forallb (fun '((l1, h1), (l2, h2)) => Qeq_bool l1 l2 && Qeq_bool h1 h2)
          (combine a b).

Example jensen2_image :
  box_eqb (imap jensen2_rows demo_box) [(1, 11#10); (-2#5, -1#5); (2, 21#10)] = true.
Proof. vm_compute. reflexivity. Qed.

(* The sign-mixed row picks the opposite endpoint for negative weights:
   1*[1,11/10] - [-1/5,-1/10] = [11/10, 13/10]. *)
Example mixed_image_row0 :
  let lh := idot [1;-1;0] demo_box in
  Qeq (fst lh) (11#10) /\ Qeq (snd lh) (13#10).
Proof. vm_compute. split; reflexivity. Qed.

Example demo_box_wf : box_wf demo_box = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions imap_sound.
Print Assumptions imap_wf.
