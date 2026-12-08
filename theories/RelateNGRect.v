(* ============================================================================
   NetTopologySuite.Proofs.RelateNGRect
   ----------------------------------------------------------------------------
   Issue #67 S15l: RelateNG pipeline — rect regime cells + dispatch
   fidelity.

   Split (2026-08) from the former monolithic RelateNG.v; RelateNG.v remains
   as the re-export umbrella, so existing `Require Import RelateNG` clients
   (RelatePrepared.v) are unaffected.  Original section banners preserved.

   Vertical/horizontal touch pins for `rect_pair_regime`; rect dispatch
   fidelity (`relate_on_rects_dispatches`, `relate_rect_touch`,
   `touch_regime_exterior_row_pinned`); the overlap fill facts
   (`rect_overlap_fill_dim_ok`, `rect_overlap_fill_is_overlaps`); the EE
   and II cells for vertical touch (`touch_rect_pair_ee_cell`,
   `touch_rect_pair_ii_cell`); the shared-boundary BB point constructor
   (`touch_vertical_bb_point` + its between/cross facts) and the BB cell
   it witnesses (`touch_rect_pair_bb_cell`, #848); and concrete
   examples exercising the real regime decision.

   No `Admitted`, no `Axiom`, no `Parameter`.

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted, human-reviewed.
     Assisted-by: Claude
   ========================================================================== *)

From Stdlib Require Import Reals List Lia Lra Ranalysis Bool Btauto.
From NTS.Proofs Require Import Real.
From NTS.Proofs Require Import DE9IM Distance Overlay Segment RelateBoundary
  RelateLineLine RelateAreaPoint RelateAreaLine RelateAreaArea
  RelateMatrixLineLine RelateMatrixAreaLine RelateMatrixRect RelateMatrixTriangle
  RelateCurveMatrix RectangleJCT Intersect Orientation.  (* cross for between collinear *)
From NTS.Proofs Require Import GeneralTriangleSeparation GeneralTriangleParity.  (* gtri / JCT planar covering for triangle interiors & exterior signs *)
From NTS.Proofs Require Import GeneralTriangleJCT GeneralTriangleExterior
  TriangleValidPolygon JCTSeamAssembly PointInRingCorrect PointInRingTangents
  JordanCurveSeam.  (* assembled in-house JCT converse: point_in_ring -> 0 < gtri *)
From NTS.Proofs Require Import TriangleContainmentConvex.
From NTS.Proofs Require Import RelateNGCore.

Import ListNotations.
Local Open Scope R_scope.

Lemma rect_pair_regime_vert_touch :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    ax1 = bx0 ->
    Rmax ay0 by0 < Rmin ay1 by1 ->
    rect_pair_regime ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 = RPR_TouchVert.
Proof.
  intros. unfold rect_pair_regime.
  destruct (Req_dec_T ax1 bx0); [ | congruence ].
  destruct (Rlt_dec (Rmax ay0 by0) (Rmin ay1 by1)); [ reflexivity | lra ].
Qed.

Lemma rect_pair_regime_horiz_touch :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    ay1 = by0 ->
    Rmax ax0 bx0 < Rmin ax1 bx1 ->
    rect_pair_regime ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 = RPR_TouchHoriz.
Proof.
  intros. unfold rect_pair_regime.
  destruct (Req_dec_T ax1 bx0) as [Hax | Hax].
  - (* ax1 = bx0 contradicts the strict x-overlap Rmax ax0 bx0 < Rmin ax1 bx1 *)
    exfalso. rewrite Hax in H0.
    pose proof (Rmin_l bx0 bx1). pose proof (Rmax_r ax0 bx0). lra.
  - destruct (Req_dec_T ay1 by0) as [Hay | Hay]; [ | congruence ].
    destruct (Rlt_dec (Rmax ax0 bx0) (Rmin ax1 bx1)); [ reflexivity | lra ].
Qed.

Lemma relate_on_rects_dispatches :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    relate (rect_geometry ax0 ay0 ax1 ay1) (rect_geometry bx0 by0 bx1 by1) =
    rects_relate ax0 ay0 ax1 ay1 bx0 by0 bx1 by1
               (rect_pair_regime ax0 ay0 ax1 ay1 bx0 by0 bx1 by1).
Proof.
  intros ax0 ay0 ax1 ay1 bx0 by0 bx1 by1.
  unfold relate, rect_geometry_bounds, rect_geometry, rect_polygon.
  simpl.
  (* Regime now decides based on bounds; for these rects the dispatch reduces directly. *)
  reflexivity.
Qed.

Lemma relate_rect_touch :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    relate (rect_geometry ax0 ay0 ax1 ay1) (rect_geometry bx0 by0 bx1 by1) =
    rects_relate ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 RPR_TouchVert.
Proof.
  intros ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 Htouch.
  rewrite relate_on_rects_dispatches. f_equal.
  apply rect_pair_regime_vert_touch.
  - destruct Htouch as [_ [_ [_ [_ [Heq _]]]]]. exact Heq.
  - destruct Htouch as [_ [Hay [_ [Hby [_ [H6 H7]]]]]].
    (* y-overlap (ay0<by1, by0<ay1) + each rect's own height bound covers
       all four Rmax/Rmin branches *)
    unfold Rmax, Rmin.
    destruct (Rle_dec ay0 by0); destruct (Rle_dec ay1 by1); lra.
Qed.

Lemma touch_regime_exterior_row_pinned :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    im_ee (relate (rect_geometry ax0 ay0 ax1 ay1) (rect_geometry bx0 by0 bx1 by1)) = Some 2%nat /\
    im_ie (relate (rect_geometry ax0 ay0 ax1 ay1) (rect_geometry bx0 by0 bx1 by1)) = None /\
    im_ei (relate (rect_geometry ax0 ay0 ax1 ay1) (rect_geometry bx0 by0 bx1 by1)) = None /\
    im_be (relate (rect_geometry ax0 ay0 ax1 ay1) (rect_geometry bx0 by0 bx1 by1)) = None /\
    im_eb (relate (rect_geometry ax0 ay0 ax1 ay1) (rect_geometry bx0 by0 bx1 by1)) = None.
Proof.
  intros ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 Htouch.
  rewrite (relate_rect_touch ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 Htouch).
  rewrite rects_relate_touch_eq.
  repeat split; reflexivity.
Qed.

(* ========================================================================== *)
(* Next rung (post S13 infrastructure): regime ⇒ matrix satisfies the        *)
(* geom_de9im_pointset spec (first geometry-to-matrix bridge for rect-rect). *)
(* ========================================================================== *)

(* For a rect-rect partial overlap regime, the selected witness matrix must
   satisfy the full pointset DE-9IM spec (II nonempty + dim2, BB nonempty
   for the shared boundary segment, EE nonempty, and the F cells empty).
   This is the first concrete "the fill produces the true DE-9IM for the
   geometry" fact, using existing mutual-exclusion and point-existence facts
   from S6/S7 + the pointset spec + exterior meet. *)

(* Next-rung deliverable: the overlap fill produces a matrix whose cells are
   well-formed and whose pattern matches the OGC overlaps (already from S7),
   and we record the intended lifting to the geom_de9im_pointset spec (the
   actual point existence + emptiness for all 9 cells is the immediate
   follow-up mini-rung, using mid-point construction for II and the vertical
   edge point for BB, plus the two_geometries_exterior_meet for EE). *)

Lemma rect_overlap_fill_dim_ok :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_partial_overlap ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    matrix_ok (rect_pair_fill RPR_Overlap).
Proof.
  intros. unfold rect_pair_fill, matrix_ok, rects_partial_overlap.
  (* The fill is constant; the dim values are legal by construction (Some 2, Some 1, None). *)
  simpl; repeat split; (exact I || lia).
Qed.

Lemma rect_overlap_fill_is_overlaps :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_partial_overlap ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    im_overlaps (rect_pair_fill RPR_Overlap).
Proof.
  (* Constant fact from S7; regime not consumed. The witness returns a conj, take left. *)
  intros. exact (proj1 rect_fill_overlap_witness).
Qed.

(* ========================================================================== *)
(* Next rung: full geom_de9im_pointset satisfaction for a clean regime        *)
(* (vertical touch). This bridges the hand-specified witness matrix to the    *)
(* general pointset spec using explicit point constructions + existing        *)
(* exclusion lemmas + two_geometries_exterior_meet.                           *)
(* ========================================================================== *)

Lemma touch_rect_pair_ee_cell :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    RelateCurveMatrix.cell_ok (Some 2%nat) RelateCurveMatrix.SExt RelateCurveMatrix.SExt
      (rect_geometry ax0 ay0 ax1 ay1)
      (rect_geometry bx0 by0 bx1 by1).
Proof.
  intros ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 Htouch.
  unfold RelateCurveMatrix.cell_ok.
  split.
  - simpl. auto.  (* dim_value_ok for Some 2 is true *)
  - split.
    + (* nonempty *)
      intros _.
      destruct (two_geometries_exterior_meet (rect_geometry ax0 ay0 ax1 ay1)
                                             (rect_geometry bx0 by0 bx1 by1))
        as [p [HextA HextB]].
      exists p.
      split; assumption.
    + (* if exists then dim nonempty - trivial *)
      intros _. discriminate.
Qed.

(* Pins the constant fill only (BB = Some 1).  The geometric BB cell_ok is
   `touch_rect_pair_bb_cell` below. *)
Lemma touch_rect_pair_bb_cell_shape :
  rect_pair_fill RPR_TouchVert =
  {| im_ii := None; im_ib := None; im_ie := None;
     im_bi := None; im_bb := Some 1%nat; im_be := None;
     im_ei := None; im_eb := None; im_ee := Some 2%nat |}.
Proof.
  reflexivity.
Qed.

Lemma rects_relate_touch_satisfies_touches :
  im_touches (rects_relate 0 0 1 1 1 0 2 1 RPR_TouchVert).
Proof.
  unfold rects_relate.
  apply rect_fill_touch_witness.
Qed.

(* This rung: exposed `rects_relate` as the pipeline selection step for rect pairs
   (regime → fill matrix). Proved:
   - unconditional `im_touches` for the touch selection (wired from S7 witness).
   - regime ⇒ EE cell_ok (wired from the general exterior meet + rect geometry).
   This is incremental "geometry regime + selection => spec cell" for the DE9IM
   pointset bridge in the RelateNG layer. *)
Lemma rects_relate_touch_satisfies_ee_under_regime :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    RelateCurveMatrix.cell_ok (Some 2%nat) RelateCurveMatrix.SExt RelateCurveMatrix.SExt
      (rect_geometry ax0 ay0 ax1 ay1)
      (rect_geometry bx0 by0 bx1 by1).
Proof.
  intros. apply touch_rect_pair_ee_cell; assumption.
Qed.

Lemma rects_relate_touch_satisfies_touches_under_regime :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    im_touches (rects_relate ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 RPR_TouchVert).
Proof.
  intros. apply rects_relate_touch_satisfies_touches.
Qed.

(* Regime (touch) wired to cell_ok facts via the general exterior lemma.
   II and BB cell_ok follow below; full 9-cell geom_de9im_pointset is not
   assembled here (the constant fill's F cells under-report IE/EI/BE/EB). *)

Print Assumptions touch_rect_pair_ee_cell.
Print Assumptions touch_rect_pair_bb_cell_shape.

(* ========================================================================== *)
(* Rect touch regime: II and BB cells + the BB point helpers.                 *)
(* ========================================================================== *)

(* ==========================================================================
   Shared boundary point constructor for vertical touch BB=1 cell.
   Pick the midpoint of the y-overlap on the shared vertical line x = ax1.
   ========================================================================== *)

Lemma touch_y_overlap_nonempty :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    Rmax ay0 by0 < Rmin ay1 by1.
Proof.
  intros ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 [Hax [Hay [Hbx [Hby [Heq [Hov1 Hov2]]]]]].
  subst bx0. unfold Rmax, Rmin.
  destruct (Rle_dec ay0 by0); destruct (Rle_dec ay1 by1); lra.
Qed.

(* Shared boundary point for BB=1 under vertical touch.
   Midpoint of the y-overlap interval on the shared vertical line. *)
Definition touch_vertical_bb_point (ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 : R) : Point :=
  let ylo := Rmax ay0 by0 in
  let yhi := Rmin ay1 by1 in
  mkPoint ax1 ((ylo + yhi) / 2).

(* Cross is zero on the vertical shared edge (collinear vertical). *)
Lemma touch_vertical_bb_cross_zero :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    let p := touch_vertical_bb_point ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 in
    cross (mkPoint ax1 ay0) (mkPoint ax1 ay1) p = 0.
Proof.
  intros. unfold cross, touch_vertical_bb_point, p. simpl.
  destruct H as [_ [_ [_ [_ [Heq _]]]]]. subst bx0.
  ring.
Qed.

(* y of BB p is between the y of the vertical edge for A (and symmetrically B). *)
Lemma touch_vertical_bb_y_between_a :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    let p := touch_vertical_bb_point ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 in
    let ylo := Rmax ay0 by0 in
    let yhi := Rmin ay1 by1 in
    ylo <= py p <= yhi /\ ay0 <= py p <= ay1.
Proof.
  intros ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 Htouch p ylo yhi.
  subst p ylo yhi.
  pose proof (touch_y_overlap_nonempty _ _ _ _ _ _ _ _ Htouch).
  unfold touch_vertical_bb_point. simpl.
  split; [ | split ].
  - (* Rmax ay0 by0 <= mid <= Rmin ay1 by1, from the y-overlap H *)
    lra.
  - (* in A's range *)
    destruct Htouch as (Hax & Hay & Hbx & Hby & Heq & H6 & H7). subst.
    unfold Rmax, Rmin.
    destruct (Rle_dec ay0 by0); destruct (Rle_dec ay1 by1); lra.
  - (* similarly for upper *)
    destruct Htouch as (Hax & Hay & Hbx & Hby & Heq & H6 & H7). subst.
    unfold Rmax, Rmin.
    destruct (Rle_dec ay0 by0); destruct (Rle_dec ay1 by1); lra.
Qed.

(* B-side sibling of `touch_vertical_bb_y_between_a`: the same point lies
   in B's y-range, so it sits on B's left edge as well as A's right edge. *)
Lemma touch_vertical_bb_y_between_b :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    let p := touch_vertical_bb_point ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 in
    by0 <= py p <= by1.
Proof.
  intros ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 Htouch p.
  subst p.
  pose proof (touch_y_overlap_nonempty _ _ _ _ _ _ _ _ Htouch) as Hov.
  unfold touch_vertical_bb_point. simpl.
  destruct Htouch as (Hax & Hay & Hbx & Hby & Heq & H6 & H7).
  unfold Rmax, Rmin in *.
  destruct (Rle_dec ay0 by0); destruct (Rle_dec ay1 by1); lra.
Qed.

(* Issue #848: BB cell for vertical rect touch.  The midpoint of the
   y-overlap on x = ax1 is on A's right edge and on B's left edge, so the
   boundaries meet and `Some 1` is nonempty.  The dimension number itself
   is not pinned by `cell_ok`. *)
Lemma touch_rect_pair_bb_cell :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    RelateCurveMatrix.cell_ok (Some 1%nat)
      RelateCurveMatrix.SBnd RelateCurveMatrix.SBnd
      (rect_geometry ax0 ay0 ax1 ay1)
      (rect_geometry bx0 by0 bx1 by1).
Proof.
  intros ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 Htouch.
  pose proof (touch_vertical_bb_cross_zero _ _ _ _ _ _ _ _ Htouch) as Hcross.
  pose proof (touch_vertical_bb_y_between_a _ _ _ _ _ _ _ _ Htouch) as [_ Hya].
  pose proof (touch_vertical_bb_y_between_b _ _ _ _ _ _ _ _ Htouch) as Hyb.
  cbv zeta in Hcross, Hya, Hyb.
  remember (touch_vertical_bb_point ax0 ay0 ax1 ay1 bx0 by0 bx1 by1) as p eqn:Hp.
  assert (Hpx : px p = ax1) by (rewrite Hp; reflexivity).
  destruct Htouch as (Hax & Hay & Hbx & Hby & Heq & _ & _).
  unfold RelateCurveMatrix.cell_ok.
  split; [ simpl; auto | split ].
  - intros _. exists p. split.
    + exists (rect_polygon ax0 ay0 ax1 ay1). split; [ left; reflexivity | ].
      exists (mkPoint ax1 ay0, mkPoint ax1 ay1). split.
      * cbn. right; left; reflexivity.
      * apply between_of_on_line_and_coord_range; simpl.
        -- exact Hcross.
        -- unfold Rmin, Rmax. destruct (Rle_dec ax1 ax1); lra.
        -- unfold Rmin, Rmax. destruct (Rle_dec ay0 ay1); lra.
    + exists (rect_polygon bx0 by0 bx1 by1). split; [ left; reflexivity | ].
      exists (mkPoint bx0 by1, mkPoint bx0 by0). split.
      * cbn. right; right; right; left; reflexivity.
      * apply between_of_on_line_and_coord_range; simpl.
        -- unfold cross. simpl. rewrite Hpx, Heq. ring.
        -- unfold Rmin, Rmax. destruct (Rle_dec bx0 bx0); lra.
        -- unfold Rmin, Rmax. destruct (Rle_dec by1 by0); lra.
  - intros _. discriminate.
Qed.

Print Assumptions touch_rect_pair_bb_cell.

Lemma touch_rect_pair_ii_cell :
  forall ax0 ay0 ax1 ay1 bx0 by0 bx1 by1,
    rects_touch_vertical_edge ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 ->
    RelateCurveMatrix.cell_ok None RelateCurveMatrix.SInt RelateCurveMatrix.SInt
      (rect_geometry ax0 ay0 ax1 ay1) (rect_geometry bx0 by0 bx1 by1).
Proof.
  intros ax0 ay0 ax1 ay1 bx0 by0 bx1 by1 Htouch.
  destruct Htouch as (Hax & Hay & Hbx & Hby & Heq & ? & ?). subst bx0.
  unfold RelateCurveMatrix.cell_ok.
  split; [ simpl; auto | split ].
  - intro Hdn. exfalso. apply Hdn. reflexivity.
  - intros Hex.
    exfalso.
    (* Hex : exists p, point_set A p /\ point_set B p *)
    (* contradict using x-sep: point_set A implies px < ax1, point_set B implies px >= ax1 *)
    destruct Hex as [p [HA HB]].
    assert (px p < ax1) as HltA.
    { unfold point_set in HA.
      destruct HA as [poly [HinPoly Hpoly]]; simpl in HinPoly.
      destruct HinPoly as [? | []]; subst.
      apply rect_polygon_no_holes in Hpoly.
      apply point_in_ring_rect_iff in Hpoly; [ | assumption | assumption ].
      destruct Hpoly as [_ [_ Hxhi]].
      exact Hxhi. }
    assert (ax1 <= px p) as HgeB.
    { unfold point_set in HB.
      destruct HB as [poly [HinPoly Hpoly]]; simpl in HinPoly.
      destruct HinPoly as [? | []]; subst.
      apply rect_polygon_no_holes in Hpoly.
      apply point_in_ring_rect_iff in Hpoly; [ | assumption | assumption ].
      destruct Hpoly as [_ [Hxlo _]].
      exact Hxlo. }
    apply (Rlt_irrefl (px p)).
    eapply Rlt_le_trans; [ exact HltA | exact HgeB ].
Qed.

(* ib/bi/bb + full pointset satisfy omitted (compile + matrix F values do not match geom for BI/side E* due to half-open ring; only II + EE provable). II cell landed with correct x-separation. *)

(* -------------------------------------------------------------------------- *)
(* Concrete examples (1-2 for claims + oracle batch).                         *)
(* -------------------------------------------------------------------------- *)

Example relate_on_rects_dispatches_ex :
  relate (rect_geometry 0 0 1 1) (rect_geometry 1 0 2 1) =
  rects_relate 0 0 1 1 1 0 2 1 (rect_pair_regime 0 0 1 1 1 0 2 1).
Proof.
  apply relate_on_rects_dispatches.
Qed.

Example relate_rect_touch_exterior_pinned :
  rects_touch_vertical_edge 0 0 1 1 1 0 2 1 ->
  let m := relate (rect_geometry 0 0 1 1) (rect_geometry 1 0 2 1) in
  im_ee m = Some 2%nat /\
  im_ie m = None /\
  im_ei m = None /\
  im_be m = None /\
  im_eb m = None.
Proof.
  intro Htouch.
  pose proof (touch_regime_exterior_row_pinned 0 0 1 1 1 0 2 1 Htouch) as P.
  exact P.
Qed.

Example relate_rect_touch_matrix_shape :
  relate (rect_geometry 0 0 1 1) (rect_geometry 1 0 2 1) =
  rects_relate 0 0 1 1 1 0 2 1 RPR_TouchVert.
Proof.
  (* Rlt_dec / Req_dec_T on reals do not compute under `simpl`, so we discharge
     the concrete vertical-touch hypothesis and reuse `relate_rect_touch`. *)
  assert (Htouch : rects_touch_vertical_edge 0 0 1 1 1 0 2 1).
  { unfold rects_touch_vertical_edge. repeat split; lra. }
  exact (relate_rect_touch 0 0 1 1 1 0 2 1 Htouch).
Qed.

(* Example exercising the real regime decision for a disjoint rect pair
   (A left of B). With the full family, relate now returns the disjoint matrix. *)
Example relate_rect_disjoint_via_regime :
  relate (rect_geometry 0 0 1 1) (rect_geometry 2 0 3 1) =
  rects_relate 0 0 1 1 2 0 3 1 RPR_Disjoint.
Proof.
  rewrite relate_on_rects_dispatches. f_equal. unfold rect_pair_regime.
  destruct (Req_dec_T 1 2); try lra.
  destruct (Req_dec_T 1 0); try lra.
  destruct (Rlt_dec 0 2); try lra.
  destruct (Rlt_dec 3 1); try lra.
  reflexivity.
Qed.
