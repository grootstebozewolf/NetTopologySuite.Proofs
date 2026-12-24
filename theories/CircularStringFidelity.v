(* ============================================================================
   NetTopologySuite.Proofs.CircularStringFidelity
   ----------------------------------------------------------------------------
   Planar geometry fidelity proofs for SQL/MM CIRCULARSTRING arcs versus
   finite polylines, instantiated with the Infrabel Lambert 72 (EPSG:31370)
   arc from ERA ontology issue #48.

   All results are planar (Euclidean R^2), not ellipsoidal.

   Contents:
   - §1  Circle existence and uniqueness from three non-collinear points
         (reusing CurveGeometry.arc_center and ArcChordApprox.arc_center_equidistant).
   - §2  Exact maximum Euclidean distance R * (1 - cos (delta / 2)) from a
         circular arc (0 < delta < PI) to its chord, attained at the midpoint.
   - §3  Exact maximum deviation R * (1 - cos (delta / (2 * n))) for n >= 1
         equal chords (strictly positive for every n >= 1), and impossibility
         of any finite polyline containing or equalling a nondegenerate arc.
   - §4  Certified numerical bounds for the Infrabel arc (1-chord deviation,
         exact equal-chord thresholds for 1 cm and 1 mm tolerances, and
         circumcentre/radius perturbation bounds for a 6-decimal midpoint).

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted, human-reviewed.
   ========================================================================== *)

From Stdlib Require Import Reals Lra Lia Psatz List Bool Factorial.
From NTS.Proofs Require Import Distance CurveGeometry ArcChordApprox ArcRectifiable.

Import ListNotations.

Local Open Scope R_scope.

(* ========================================================================== *)
(* §1  Circle existence and uniqueness from three non-collinear points        *)
(* ========================================================================== *)

Lemma circ_fid_div_le_0 : forall a b : R, 0 <= a -> 0 < b -> 0 <= a / b.
Proof. intros a b Ha Hb. unfold Rdiv. apply Rmult_le_pos; [exact Ha | left; apply Rinv_0_lt_compat; exact Hb]. Qed.

Lemma circ_fid_lt_div_l : forall a b c : R, 0 < b -> a < c * b -> a / b < c.
Proof. intros a b c Hb H. apply (Rmult_lt_reg_r b); [exact Hb | unfold Rdiv; rewrite Rmult_assoc, Rinv_l; lra]. Qed.

Lemma circ_fid_le_div_l : forall a b c : R, 0 < b -> a <= c * b -> a / b <= c.
Proof. intros a b c Hb H. apply (Rmult_le_reg_r b); [exact Hb | unfold Rdiv; rewrite Rmult_assoc, Rinv_l; lra]. Qed.

Lemma circ_fid_le_div_r : forall a b c : R, 0 < b -> c * b <= a -> c <= a / b.
Proof. intros a b c Hb H. apply (Rmult_le_reg_r b); [exact Hb | unfold Rdiv; rewrite Rmult_assoc, Rinv_l; lra]. Qed.

Lemma circ_fid_div_le_l_inv : forall a b c : R, 0 < b -> a / b <= c -> a <= c * b.
Proof. intros a b c Hb H. apply (Rmult_le_compat_r b) in H; [| lra]. unfold Rdiv in H; rewrite Rmult_assoc, Rinv_l in H; lra. Qed.

Lemma circ_fid_div_le_r_inv : forall a b c : R, 0 < b -> c <= a / b -> c * b <= a.
Proof. intros a b c Hb H. apply (Rmult_le_compat_r b) in H; [| lra]. unfold Rdiv in H; rewrite Rmult_assoc, Rinv_l in H; lra. Qed.

Lemma circ_fid_point_eq : forall P Q : Point,
  px P = px Q -> py P = py Q -> P = Q.
Proof.
  intros [x1 y1] [x2 y2] Hx Hy; simpl in *; congruence.
Qed.

Lemma circ_fid_arc_radius_pos : forall a : CircularArc,
  valid_arc a -> 0 < arc_radius a.
Proof.
  intros a Hv.
  rewrite arc_radius_eq_sqrt.
  apply sqrt_lt_R0.
  unfold arc_radius_sq, dist_sq.
  destruct (Req_dec (px (arc_center a) - px (arc_start a)) 0) as [Hx|Hx];
  destruct (Req_dec (py (arc_center a) - py (arc_start a)) 0) as [Hy|Hy].
  - exfalso.
    pose proof (arc_center_equidistant a Hv) as [Hsm Hse].
    unfold dist_sq in Hsm, Hse.
    assert (Hcx : px (arc_center a) = px (arc_start a)) by lra.
    assert (Hcy : py (arc_center a) = py (arc_start a)) by lra.
    rewrite Hcx, Hcy in Hsm.
    set (dx := px (arc_start a) - px (arc_mid a)) in *.
    set (dy := py (arc_start a) - py (arc_mid a)) in *.
    assert (Hdx0 : dx * dx = 0) by nra.
    assert (Hdy0 : dy * dy = 0) by nra.
    apply Rmult_integral in Hdx0; apply Rmult_integral in Hdy0.
    assert (Hmx : px (arc_mid a) = px (arc_start a)) by (unfold dx in *; destruct Hdx0; lra).
    assert (Hmy : py (arc_mid a) = py (arc_start a)) by (unfold dy in *; destruct Hdy0; lra).
    unfold valid_arc in Hv. rewrite Hmx, Hmy in Hv. apply Hv. ring.
  - nra.
  - nra.
  - nra.
Qed.

Theorem circle_center_unique : forall (a : CircularArc) (O : Point) (r : R),
  valid_arc a ->
  0 <= r ->
  dist O (arc_start a) = r ->
  dist O (arc_mid a) = r ->
  dist O (arc_end a) = r ->
  O = arc_center a /\ r = arc_radius a.
Proof.
  intros a O r Hv Hr Hs Hm He.
  pose proof (arc_center_equidistant a Hv) as [Hcm Hce].
  assert (Hsq_s : dist_sq O (arc_start a) = r * r).
  { unfold dist in Hs. rewrite <- Hs, sqrt_sqrt; [reflexivity | unfold dist_sq; apply Rplus_le_le_0_compat; apply Rle_0_sqr]. }
  assert (Hsq_m : dist_sq O (arc_mid a) = r * r).
  { unfold dist in Hm. rewrite <- Hm, sqrt_sqrt; [reflexivity | unfold dist_sq; apply Rplus_le_le_0_compat; apply Rle_0_sqr]. }
  assert (Hsq_e : dist_sq O (arc_end a) = r * r).
  { unfold dist in He. rewrite <- He, sqrt_sqrt; [reflexivity | unfold dist_sq; apply Rplus_le_le_0_compat; apply Rle_0_sqr]. }
  unfold dist_sq in Hcm, Hce, Hsq_s, Hsq_m, Hsq_e.
  unfold valid_arc in Hv.
  set (ax := px (arc_start a)) in *. set (ay := py (arc_start a)) in *.
  set (bx := px (arc_mid a)) in *.   set (by_ := py (arc_mid a)) in *.
  set (cx := px (arc_end a)) in *.   set (cy := py (arc_end a)) in *.
  set (ox := px O) in *.             set (oy := py O) in *.
  set (ux := px (arc_center a)) in *. set (uy := py (arc_center a)) in *.
  assert (Heq1 : (bx - ax) * (ox - ux) + (by_ - ay) * (oy - uy) = 0).
  { assert (Hid : 2 * ((bx - ax) * (ox - ux) + (by_ - ay) * (oy - uy))
                  = ((ox - ax)*(ox - ax) + (oy - ay)*(oy - ay)
                     - ((ox - bx)*(ox - bx) + (oy - by_)*(oy - by_)))
                  - ((ux - ax)*(ux - ax) + (uy - ay)*(uy - ay)
                     - ((ux - bx)*(ux - bx) + (uy - by_)*(uy - by_)))) by ring.
    lra. }
  assert (Heq2 : (cx - ax) * (ox - ux) + (cy - ay) * (oy - uy) = 0).
  { assert (Hid : 2 * ((cx - ax) * (ox - ux) + (cy - ay) * (oy - uy))
                  = ((ox - ax)*(ox - ax) + (oy - ay)*(oy - ay)
                     - ((ox - cx)*(ox - cx) + (oy - cy)*(oy - cy)))
                  - ((ux - ax)*(ux - ax) + (uy - ay)*(uy - ay)
                     - ((ux - cx)*(ux - cx) + (uy - cy)*(uy - cy)))) by ring.
    lra. }
  assert (Hdx : ((bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)) * (ox - ux) = 0).
  { assert (Hid : ((bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)) * (ox - ux)
                  = (cy - ay) * ((bx - ax) * (ox - ux) + (by_ - ay) * (oy - uy))
                  - (by_ - ay) * ((cx - ax) * (ox - ux) + (cy - ay) * (oy - uy))) by ring.
    rewrite Hid, Heq1, Heq2; ring. }
  assert (Hdy : ((bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)) * (oy - uy) = 0).
  { assert (Hid : ((bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)) * (oy - uy)
                  = (bx - ax) * ((cx - ax) * (ox - ux) + (cy - ay) * (oy - uy))
                  - (cx - ax) * ((bx - ax) * (ox - ux) + (by_ - ay) * (oy - uy))) by ring.
    rewrite Hid, Heq1, Heq2; ring. }
  assert (Hox : ox = ux) by (apply Rmult_integral in Hdx; destruct Hdx; [contradiction | lra]).
  assert (Hoy : oy = uy) by (apply Rmult_integral in Hdy; destruct Hdy; [contradiction | lra]).
  assert (HO : O = arc_center a) by (apply circ_fid_point_eq; assumption).
  split; [exact HO |].
  subst O.
  rewrite <- Hs.
  unfold arc_radius, arc_radius_sq, dist.
  reflexivity.
Qed.

Theorem three_noncollinear_unique_circle : forall a : CircularArc,
  valid_arc a ->
  exists! O : Point,
    exists r : R,
      0 < r /\
      dist O (arc_start a) = r /\
      dist O (arc_mid a) = r /\
      dist O (arc_end a) = r.
Proof.
  intros a Hv.
  exists (arc_center a).
  split.
  - exists (arc_radius a).
    pose proof (circ_fid_arc_radius_pos a Hv) as Hpos.
    pose proof (arc_center_equidistant a Hv) as [Hcm Hce].
    split; [exact Hpos | split; [unfold arc_radius, dist; reflexivity | split; [unfold arc_radius, dist; f_equal; symmetry; exact Hcm | unfold arc_radius, dist; f_equal; symmetry; exact Hce]]].
  - intros O [r [Hpos [Hs [Hm He]]]].
    destruct (circle_center_unique a O r Hv ltac:(lra) Hs Hm He) as [HO _].
    symmetry; exact HO.
Qed.

(* ========================================================================== *)
(* §2  Exact maximum distance from a circular arc to its chord                *)
(* ========================================================================== *)

Definition arc_point (O : Point) (R_rad theta : R) : Point :=
  mkPoint (px O + R_rad * cos theta) (py O + R_rad * sin theta).

Definition on_segment (A B X : Point) : Prop :=
  exists t : R, 0 <= t <= 1 /\
    px X = (1 - t) * px A + t * px B /\
    py X = (1 - t) * py A + t * py B.

Lemma circ_fid_cos_phi_ge : forall delta phi : R,
  0 < delta -> delta < PI ->
  - (delta / 2) <= phi -> phi <= delta / 2 ->
  cos (delta / 2) <= cos phi.
Proof.
  intros delta phi Hd Hpi Hlo Hhi.
  destruct (Rle_dec 0 phi) as [Hp|Hp].
  - destruct (Req_dec phi (delta / 2)) as [Heq|Hne].
    + subst; lra.
    + left. apply cos_decreasing_1; lra.
  - rewrite <- (cos_neg phi).
    destruct (Req_dec (- phi) (delta / 2)) as [Heq|Hne].
    + rewrite Heq; lra.
    + left. apply cos_decreasing_1; lra.
Qed.

Lemma circ_fid_sin_monotone_half : forall delta phi : R,
  0 < delta -> delta < PI ->
  - (delta / 2) <= phi -> phi <= delta / 2 ->
  - sin (delta / 2) <= sin phi <= sin (delta / 2).
Proof.
  intros delta phi Hd Hpi Hlo Hhi.
  split.
  - rewrite <- (sin_neg (delta / 2)).
    destruct (Req_dec (- (delta / 2)) phi) as [Heq|Hne].
    + rewrite Heq; lra.
    + left. apply sin_increasing_1; lra.
  - destruct (Req_dec phi (delta / 2)) as [Heq|Hne].
    + rewrite Heq; lra.
    + left. apply sin_increasing_1; lra.
Qed.

Lemma circ_fid_arc_chord_decomp : forall (O : Point) (R_rad alpha delta theta t : R),
  let mu := alpha + delta / 2 in
  let phi := theta - mu in
  let A := arc_point O R_rad alpha in
  let B := arc_point O R_rad (alpha + delta) in
  let P := arc_point O R_rad theta in
  let X := mkPoint ((1 - t) * px A + t * px B) ((1 - t) * py A + t * py B) in
  dist_sq P X =
    (R_rad * (cos phi - cos (delta / 2))) * (R_rad * (cos phi - cos (delta / 2))) +
    (R_rad * (sin phi - (2 * t - 1) * sin (delta / 2))) *
    (R_rad * (sin phi - (2 * t - 1) * sin (delta / 2))).
Proof.
  intros O R_rad alpha delta theta t mu phi A B P X.
  unfold dist_sq, X, P, A, B, arc_point; simpl.
  assert (Hth : theta = mu + phi) by (unfold phi; lra).
  assert (Ha : alpha = mu - delta / 2) by (unfold mu; lra).
  assert (Hb : alpha + delta = mu + delta / 2) by (unfold mu; lra).
  rewrite Hb, Ha, Hth.
  rewrite !cos_plus, !cos_minus, !sin_plus, !sin_minus.
  pose proof (sin2_cos2 mu) as Hsc.
  unfold Rsqr in Hsc.
  set (cm := cos mu) in *. set (sm := sin mu) in *.
  set (cp := cos phi) in *. set (sp := sin phi) in *.
  set (cd := cos (delta / 2)) in *. set (sd := sin (delta / 2)) in *.
  set (u := R_rad * (cp - cd)).
  set (v := R_rad * (sp - (2 * t - 1) * sd)).
  assert (Hdx : px O + R_rad * (cm * cp - sm * sp) -
                ((1 - t) * (px O + R_rad * (cm * cd + sm * sd)) +
                 t * (px O + R_rad * (cm * cd - sm * sd)))
                = cm * u - sm * v) by (unfold u, v; ring).
  assert (Hdy : py O + R_rad * (sm * cp + cm * sp) -
                ((1 - t) * (py O + R_rad * (sm * cd - cm * sd)) +
                 t * (py O + R_rad * (sm * cd + cm * sd)))
                = sm * u + cm * v) by (unfold u, v; ring).
  rewrite Hdx, Hdy.
  assert (Hrot : (cm * u - sm * v) * (cm * u - sm * v) +
                 (sm * u + cm * v) * (sm * u + cm * v)
                 = (sm * sm + cm * cm) * (u * u + v * v)) by ring.
  rewrite Hrot, Hsc. ring.
Qed.

Theorem arc_point_dist_to_chord_exact :
  forall (O : Point) (R_rad alpha delta theta : R),
    0 < R_rad -> 0 < delta -> delta < PI ->
    alpha <= theta <= alpha + delta ->
    let A := arc_point O R_rad alpha in
    let B := arc_point O R_rad (alpha + delta) in
    let P := arc_point O R_rad theta in
    let phi := theta - (alpha + delta / 2) in
    (forall X : Point, on_segment A B X ->
       R_rad * (cos phi - cos (delta / 2)) <= dist P X) /\
    (exists Q : Point, on_segment A B Q /\
       dist P Q = R_rad * (cos phi - cos (delta / 2))).
Proof.
  intros O R_rad alpha delta theta HR Hd Hpi [Hlo Hhi] A B P phi.
  assert (Hphi_lo : - (delta / 2) <= phi) by (unfold phi; lra).
  assert (Hphi_hi : phi <= delta / 2) by (unfold phi; lra).
  pose proof (circ_fid_cos_phi_ge delta phi Hd Hpi Hphi_lo Hphi_hi) as Hcos.
  pose proof (circ_fid_sin_monotone_half delta phi Hd Hpi Hphi_lo Hphi_hi) as [Hsin_lo Hsin_hi].
  assert (Hsd_pos : 0 < sin (delta / 2)) by (apply sin_gt_0; lra).
  assert (Hnn : 0 <= R_rad * (cos phi - cos (delta / 2))) by nra.
  split.
  - intros X [t [[Ht0 Ht1] [Hx Hy]]].
    assert (HX : X = mkPoint ((1 - t) * px A + t * px B) ((1 - t) * py A + t * py B)).
    { apply circ_fid_point_eq; simpl; assumption. }
    rewrite HX.
    unfold dist.
    rewrite <- (sqrt_square (R_rad * (cos phi - cos (delta / 2)))); [| exact Hnn].
    apply sqrt_le_1_alt.
    unfold P, A, B.
    rewrite (circ_fid_arc_chord_decomp O R_rad alpha delta theta t).
    unfold phi.
    pose proof (Rle_0_sqr (R_rad * (sin (theta - (alpha + delta / 2)) - (2 * t - 1) * sin (delta / 2)))) as Hs2.
    unfold Rsqr in Hs2; lra.
  - set (t0 := (sin phi + sin (delta / 2)) / (2 * sin (delta / 2))).
    assert (Ht0_lo : 0 <= t0).
    { unfold t0. apply circ_fid_div_le_0; lra. }
    assert (Ht0_hi : t0 <= 1).
    { unfold t0. apply (Rmult_le_reg_r (2 * sin (delta / 2))); [lra | unfold Rdiv; rewrite Rmult_assoc, Rinv_l; lra]. }
    set (Q := mkPoint ((1 - t0) * px A + t0 * px B) ((1 - t0) * py A + t0 * py B)).
    exists Q. split.
    + exists t0. repeat split; try assumption; reflexivity.
    + unfold dist, Q, P, A, B.
      rewrite (circ_fid_arc_chord_decomp O R_rad alpha delta theta t0).
      assert (Hv0 : sin (theta - (alpha + delta / 2)) - (2 * t0 - 1) * sin (delta / 2) = 0).
      { unfold t0, phi. field. lra. }
      rewrite Hv0. unfold phi.
      replace (R_rad * (cos (theta - (alpha + delta / 2)) - cos (delta / 2)) * (R_rad * (cos (theta - (alpha + delta / 2)) - cos (delta / 2))) + R_rad * 0 * (R_rad * 0))
        with ((R_rad * (cos (theta - (alpha + delta / 2)) - cos (delta / 2))) * (R_rad * (cos (theta - (alpha + delta / 2)) - cos (delta / 2)))) by ring.
      apply sqrt_square; exact Hnn.
Qed.

Theorem arc_to_chord_max_deviation :
  forall (O : Point) (R_rad alpha delta : R),
    0 < R_rad -> 0 < delta -> delta < PI ->
    let A := arc_point O R_rad alpha in
    let B := arc_point O R_rad (alpha + delta) in
    let M := arc_point O R_rad (alpha + delta / 2) in
    (forall theta : R, alpha <= theta <= alpha + delta ->
       exists Q : Point, on_segment A B Q /\
         dist (arc_point O R_rad theta) Q <= R_rad * (1 - cos (delta / 2))) /\
    (forall X : Point, on_segment A B X ->
       R_rad * (1 - cos (delta / 2)) <= dist M X) /\
    (exists Q : Point, on_segment A B Q /\
       dist M Q = R_rad * (1 - cos (delta / 2))).
Proof.
  intros O R_rad alpha delta HR Hd Hpi A B M.
  repeat split.
  - intros theta Hth.
    destruct (arc_point_dist_to_chord_exact O R_rad alpha delta theta HR Hd Hpi Hth)
      as [_ [Q [HQ Hdist]]].
    exists Q; split; [exact HQ |].
    rewrite Hdist.
    pose proof (COS_bound (theta - (alpha + delta / 2))) as [_ Hc1].
    nra.
  - intros X HX.
    assert (Hmid : alpha <= alpha + delta / 2 <= alpha + delta) by lra.
    destruct (arc_point_dist_to_chord_exact O R_rad alpha delta (alpha + delta / 2) HR Hd Hpi Hmid)
      as [Hlb _].
    specialize (Hlb X HX).
    replace (alpha + delta / 2 - (alpha + delta / 2)) with 0 in Hlb by ring.
    rewrite cos_0 in Hlb. exact Hlb.
  - assert (Hmid : alpha <= alpha + delta / 2 <= alpha + delta) by lra.
    destruct (arc_point_dist_to_chord_exact O R_rad alpha delta (alpha + delta / 2) HR Hd Hpi Hmid)
      as [_ [Q [HQ Hdist]]].
    replace (alpha + delta / 2 - (alpha + delta / 2)) with 0 in Hdist by ring.
    rewrite cos_0 in Hdist.
    exists Q; split; assumption.
Qed.

(* ========================================================================== *)
(* §3  n equal chords and impossibility of exact polyline representation      *)
(* ========================================================================== *)

Definition equal_chord_vertex (O : Point) (R_rad alpha delta : R) (n k : nat) : Point :=
  arc_point O R_rad (alpha + INR k * (delta / INR n)).

Definition on_equal_chord_polyline (O : Point) (R_rad alpha delta : R) (n : nat) (X : Point) : Prop :=
  exists k : nat, (k < n)%nat /\
    on_segment (equal_chord_vertex O R_rad alpha delta n k)
               (equal_chord_vertex O R_rad alpha delta n (S k)) X.

Lemma circ_fid_deviation_pos : forall (R_rad delta : R) (n : nat),
  0 < R_rad -> 0 < delta -> delta < PI -> (1 <= n)%nat ->
  0 < R_rad * (1 - cos (delta / (2 * INR n))).
Proof.
  intros R_rad delta n HR Hd Hpi Hn.
  assert (HnR : 1 <= INR n) by (apply le_INR in Hn; simpl in Hn; lra).
  assert (Harg_pos : 0 < delta / (2 * INR n)).
  { apply Rdiv_lt_0_compat; lra. }
  assert (Harg_lt : delta / (2 * INR n) < PI).
  { apply circ_fid_lt_div_l; [lra | nra]. }
  assert (Hcos_lt : cos (delta / (2 * INR n)) < 1).
  { rewrite <- cos_0. apply cos_decreasing_1; lra. }
  nra.
Qed.

Lemma circ_fid_nat_slot : forall (n : nat) (x : R),
  (1 <= n)%nat -> 0 <= x <= INR n ->
  exists k : nat, (k < n)%nat /\ INR k <= x <= INR (S k).
Proof.
  intros n x Hn [Hx0 Hxn].
  induction n as [| m IH].
  - lia.
  - destruct m as [| m'].
    + exists 0%nat; split; [lia | simpl in *; lra].
    + destruct (Rle_dec x (INR (S m'))) as [Hle|Hgt].
      * destruct (IH ltac:(lia) Hle) as [k [Hk [H1 H2]]].
        exists k; split; [lia | split; assumption].
      * exists (S m'); split; [lia | split; lra].
Qed.

Lemma circ_fid_vertex_proj_le : forall (O : Point) (R_rad alpha delta : R) (n k j : nat),
  0 < R_rad -> 0 < delta -> delta < PI ->
  (1 <= n)%nat -> (k < n)%nat -> (j <= n)%nat ->
  let beta := alpha + (INR k + 1 / 2) * (delta / INR n) in
  let V := equal_chord_vertex O R_rad alpha delta n j in
  (px V - px O) * cos beta + (py V - py O) * sin beta
    <= R_rad * cos (delta / (2 * INR n)).
Proof.
  intros O R_rad alpha delta n k j HR Hd Hpi Hn Hk Hj beta V.
  unfold V, equal_chord_vertex, arc_point; simpl.
  replace (px O + R_rad * cos (alpha + INR j * (delta / INR n)) - px O)
    with (R_rad * cos (alpha + INR j * (delta / INR n))) by ring.
  replace (py O + R_rad * sin (alpha + INR j * (delta / INR n)) - py O)
    with (R_rad * sin (alpha + INR j * (delta / INR n))) by ring.
  replace (R_rad * cos (alpha + INR j * (delta / INR n)) * cos beta +
           R_rad * sin (alpha + INR j * (delta / INR n)) * sin beta)
    with (R_rad * cos ((alpha + INR j * (delta / INR n)) - beta))
    by (rewrite cos_minus; ring).
  apply Rmult_le_compat_l; [lra |].
  assert (HnR : 1 <= INR n) by (apply le_INR in Hn; simpl in Hn; lra).
  assert (Hstep : 0 < delta / INR n) by (apply Rdiv_lt_0_compat; lra).
  set (diff := (alpha + INR j * (delta / INR n)) - beta).
  assert (Hdiff_eq : diff = (INR j - INR k - 1 / 2) * (delta / INR n))
    by (unfold diff, beta; ring).
  assert (Hjk_abs : 1 / 2 <= Rabs (INR j - INR k - 1 / 2)).
  { destruct (Compare_dec.le_lt_dec j k) as [Hle|Hgt].
    - apply le_INR in Hle.
      rewrite Rabs_left; lra.
    - assert (Hge : (S k <= j)%nat) by lia.
      apply le_INR in Hge. rewrite S_INR in Hge.
      rewrite Rabs_right; lra. }
  assert (Hjk_ub : Rabs (INR j - INR k - 1 / 2) <= INR n).
  { apply le_INR in Hj. assert (Hk1 : (S k <= n)%nat) by lia. apply le_INR in Hk1. rewrite S_INR in Hk1.
    pose proof (pos_INR j). pose proof (pos_INR k).
    unfold Rabs; destruct Rcase_abs; lra. }
  assert (Habs_lo : delta / (2 * INR n) <= Rabs diff).
  { rewrite Hdiff_eq, Rabs_mult, (Rabs_right (delta / INR n)); [| lra].
    replace (delta / (2 * INR n)) with ((1 / 2) * (delta / INR n)) by (field; lra).
    apply Rmult_le_compat_r; lra. }
  assert (Habs_hi : Rabs diff <= PI).
  { rewrite Hdiff_eq, Rabs_mult, (Rabs_right (delta / INR n)); [| lra].
    assert (H1 : Rabs (INR j - INR k - 1 / 2) * (delta / INR n) <= INR n * (delta / INR n))
      by (apply Rmult_le_compat_r; lra).
    replace (INR n * (delta / INR n)) with delta in H1 by (field; lra).
    lra. }
  assert (Hcos_abs : cos diff = cos (Rabs diff)).
  { unfold Rabs; destruct Rcase_abs; [rewrite cos_neg |]; reflexivity. }
  rewrite Hcos_abs.
  apply cos_decr_1; try lra; try apply Rabs_pos; apply circ_fid_div_le_0; lra.
Qed.

Lemma circ_fid_cauchy_schwarz_unit : forall (dx dy beta : R),
  dx * cos beta + dy * sin beta <= sqrt (dx * dx + dy * dy).
Proof.
  intros dx dy beta.
  destruct (Rle_dec (dx * cos beta + dy * sin beta) 0) as [Hneg|Hpos].
  - pose proof (sqrt_pos (dx * dx + dy * dy)). lra.
  - rewrite <- (sqrt_square (dx * cos beta + dy * sin beta)); [| lra].
    apply sqrt_le_1_alt.
    pose proof (sin2_cos2 beta) as Hsc. unfold Rsqr in Hsc.
    assert (Hlag : (dx * dx + dy * dy) * (sin beta * sin beta + cos beta * cos beta)
                   - (dx * cos beta + dy * sin beta) * (dx * cos beta + dy * sin beta)
                   = (dx * sin beta - dy * cos beta) * (dx * sin beta - dy * cos beta)) by ring.
    rewrite Hsc in Hlag.
    pose proof (Rle_0_sqr (dx * sin beta - dy * cos beta)) as Hs.
    unfold Rsqr in Hs. lra.
Qed.

Theorem n_equal_chords_max_deviation :
  forall (O : Point) (R_rad alpha delta : R) (n : nat),
    0 < R_rad -> 0 < delta -> delta < PI -> (1 <= n)%nat ->
    0 < R_rad * (1 - cos (delta / (2 * INR n))) /\
    (forall theta : R, alpha <= theta <= alpha + delta ->
       exists Q : Point, on_equal_chord_polyline O R_rad alpha delta n Q /\
         dist (arc_point O R_rad theta) Q <= R_rad * (1 - cos (delta / (2 * INR n)))) /\
    (forall k : nat, (k < n)%nat ->
       let M_k := arc_point O R_rad (alpha + (INR k + 1 / 2) * (delta / INR n)) in
       (forall X : Point, on_equal_chord_polyline O R_rad alpha delta n X ->
          R_rad * (1 - cos (delta / (2 * INR n))) <= dist M_k X) /\
       (exists Q : Point, on_equal_chord_polyline O R_rad alpha delta n Q /\
          dist M_k Q = R_rad * (1 - cos (delta / (2 * INR n))))).
Proof.
  intros O R_rad alpha delta n HR Hd Hpi Hn.
  assert (HnR : 1 <= INR n) by (apply le_INR in Hn; simpl in Hn; lra).
  assert (Hdn_pos : 0 < delta / INR n) by (apply Rdiv_lt_0_compat; lra).
  assert (Hdn_lt : delta / INR n < PI).
  { apply circ_fid_lt_div_l; [lra | nra]. }
  assert (Hhalf_eq : delta / INR n / 2 = delta / (2 * INR n)) by (field; lra).
  split; [apply circ_fid_deviation_pos; assumption | split].
  - intros theta [Hlo Hhi].
    set (x := (theta - alpha) * INR n / delta).
    assert (Hx_lo : 0 <= x).
    { unfold x. apply circ_fid_div_le_0; nra. }
    assert (Hx_hi : x <= INR n).
    { unfold x. apply circ_fid_le_div_l; [lra | nra]. }
    destruct (circ_fid_nat_slot n x Hn ltac:(split; assumption)) as [k [Hk [Hk1 Hk2]]].
    set (alpha_k := alpha + INR k * (delta / INR n)).
    assert (Hth_lo : alpha_k <= theta).
    { unfold alpha_k, x in *.
      assert (H1 : INR k * delta <= (theta - alpha) * INR n)
        by (apply circ_fid_div_le_r_inv in Hk1; [lra | lra]).
      assert (H2 : INR k * (delta / INR n) <= theta - alpha).
      { replace (INR k * (delta / INR n)) with (INR k * delta / INR n) by (field; lra).
        apply circ_fid_le_div_l; [lra | lra]. }
      lra. }
    assert (Hth_hi : theta <= alpha_k + delta / INR n).
    { unfold alpha_k, x in *.
      rewrite S_INR in Hk2.
      assert (H1 : (theta - alpha) * INR n <= (INR k + 1) * delta)
        by (apply circ_fid_div_le_l_inv in Hk2; [lra | lra]).
      assert (H2 : theta - alpha <= (INR k + 1) * delta / INR n).
      { apply circ_fid_le_div_r; [lra | lra]. }
      replace ((INR k + 1) * delta / INR n) with (INR k * (delta / INR n) + delta / INR n) in H2
        by (field; lra).
      lra. }
    destruct (arc_to_chord_max_deviation O R_rad alpha_k (delta / INR n) HR Hdn_pos Hdn_lt)
      as [Hub _].
    destruct (Hub theta ltac:(split; assumption)) as [Q [HQ Hdist]].
    exists Q; split.
      * exists k; split; [exact Hk |].
        unfold equal_chord_vertex.
        replace (alpha + INR (S k) * (delta / INR n)) with (alpha_k + delta / INR n)
          by (unfold alpha_k; rewrite S_INR; ring).
        exact HQ.
      * rewrite Hhalf_eq in Hdist. exact Hdist.
  - intros k Hk M_k; split.
    + intros X [j [Hj [t [[Ht0 Ht1] [Hx Hy]]]]].
    set (beta := alpha + (INR k + 1 / 2) * (delta / INR n)).
    pose proof (circ_fid_vertex_proj_le O R_rad alpha delta n k j HR Hd Hpi Hn Hk ltac:(lia)) as HV1.
    pose proof (circ_fid_vertex_proj_le O R_rad alpha delta n k (S j) HR Hd Hpi Hn Hk ltac:(lia)) as HV2.
    set (V1 := equal_chord_vertex O R_rad alpha delta n j) in *.
    set (V2 := equal_chord_vertex O R_rad alpha delta n (S j)) in *.
    assert (HX_proj : (px X - px O) * cos beta + (py X - py O) * sin beta
                      <= R_rad * cos (delta / (2 * INR n))).
    { rewrite Hx, Hy.
      replace (((1 - t) * px V1 + t * px V2 - px O) * cos beta +
               ((1 - t) * py V1 + t * py V2 - py O) * sin beta)
        with ((1 - t) * ((px V1 - px O) * cos beta + (py V1 - py O) * sin beta) +
              t * ((px V2 - px O) * cos beta + (py V2 - py O) * sin beta)) by ring.
      change ((px V1 - px O) * cos beta + (py V1 - py O) * sin beta <= R_rad * cos (delta / (2 * INR n))) in HV1.
      change ((px V2 - px O) * cos beta + (py V2 - py O) * sin beta <= R_rad * cos (delta / (2 * INR n))) in HV2.
      set (p1 := (px V1 - px O) * cos beta + (py V1 - py O) * sin beta) in *.
      set (p2 := (px V2 - px O) * cos beta + (py V2 - py O) * sin beta) in *.
      set (Bd := R_rad * cos (delta / (2 * INR n))) in *.
      nra. }
    assert (HM_proj : (px M_k - px O) * cos beta + (py M_k - py O) * sin beta = R_rad).
    { unfold M_k, beta, arc_point; simpl.
      pose proof (sin2_cos2 (alpha + (INR k + 1 / 2) * (delta / INR n))) as Hsc.
      unfold Rsqr in Hsc.
      set (c := cos (alpha + (INR k + 1 / 2) * (delta / INR n))) in *.
      set (s := sin (alpha + (INR k + 1 / 2) * (delta / INR n))) in *.
      nra. }
    assert (Hdiff_proj : R_rad * (1 - cos (delta / (2 * INR n)))
                         <= (px M_k - px X) * cos beta + (py M_k - py X) * sin beta).
    { replace ((px M_k - px X) * cos beta + (py M_k - py X) * sin beta)
        with (((px M_k - px O) * cos beta + (py M_k - py O) * sin beta) -
              ((px X - px O) * cos beta + (py X - py O) * sin beta)) by ring.
      lra. }
    pose proof (circ_fid_cauchy_schwarz_unit (px M_k - px X) (py M_k - py X) beta) as Hcs.
    unfold dist, dist_sq. lra.
    + set (alpha_k := alpha + INR k * (delta / INR n)).
    destruct (arc_to_chord_max_deviation O R_rad alpha_k (delta / INR n) HR Hdn_pos Hdn_lt)
      as [_ [_ [Q [HQ Hdist]]]].
    exists Q; split.
      * exists k; split; [exact Hk |].
      unfold equal_chord_vertex.
      replace (alpha + INR (S k) * (delta / INR n)) with (alpha_k + delta / INR n)
        by (unfold alpha_k; rewrite S_INR; ring).
      exact HQ.
      * rewrite Hhalf_eq in Hdist.
      replace (alpha_k + delta / (2 * INR n))
        with (alpha + (INR k + 1 / 2) * (delta / INR n)) in Hdist
        by (unfold alpha_k; field; lra).
      exact Hdist.
Qed.

(* --- Impossibility of exact finite polyline representation --- *)

Definition on_polyline (segs : list (Point * Point)) (X : Point) : Prop :=
  Exists (fun s => on_segment (fst s) (snd s) X) segs.

Lemma circ_fid_segment_circle_at_most_two :
  forall (O A B P1 P2 P3 : Point) (R_rad : R),
    on_segment A B P1 -> on_segment A B P2 -> on_segment A B P3 ->
    dist_sq O P1 = R_rad * R_rad ->
    dist_sq O P2 = R_rad * R_rad ->
    dist_sq O P3 = R_rad * R_rad ->
    P1 = P2 \/ P1 = P3 \/ P2 = P3.
Proof.
  intros O A B P1 P2 P3 R_rad
         [t1 [_ [Hx1 Hy1]]] [t2 [_ [Hx2 Hy2]]] [t3 [_ [Hx3 Hy3]]]
         Hd1 Hd2 Hd3.
  set (dx := px B - px A). set (dy := py B - py A).
  set (a := dx * dx + dy * dy).
  destruct (Req_dec a 0) as [Ha0 | Han].
  - assert (Hdx0 : dx * dx = 0) by (unfold a in Ha0; nra).
    assert (Hdy0 : dy * dy = 0) by (unfold a in Ha0; nra).
    apply Rmult_integral in Hdx0; apply Rmult_integral in Hdy0.
    assert (Hbx : px B = px A) by (unfold dx in *; destruct Hdx0; lra).
    assert (Hby : py B = py A) by (unfold dy in *; destruct Hdy0; lra).
    left. apply circ_fid_point_eq; [rewrite Hx1, Hx2, Hbx | rewrite Hy1, Hy2, Hby]; ring.
  - unfold dist_sq in Hd1, Hd2, Hd3.
    rewrite Hx1, Hy1 in Hd1. rewrite Hx2, Hy2 in Hd2. rewrite Hx3, Hy3 in Hd3.
    set (ux := px A - px O). set (uy := py A - py O).
    set (b := 2 * (ux * dx + uy * dy)).
    set (c := ux * ux + uy * uy - R_rad * R_rad).
    assert (Hq : forall t,
      (px O - ((1 - t) * px A + t * px B)) * (px O - ((1 - t) * px A + t * px B)) +
      (py O - ((1 - t) * py A + t * py B)) * (py O - ((1 - t) * py A + t * py B)) = R_rad * R_rad ->
      a * t * t + b * t + c = 0).
    { intros t Ht. unfold a, b, c, dx, dy, ux, uy.
      assert (Hid :
        (px B - px A) * (px B - px A) * t * t + (py B - py A) * (py B - py A) * t * t
        + 2 * ((px A - px O) * (px B - px A) + (py A - py O) * (py B - py A)) * t
        + ((px A - px O) * (px A - px O) + (py A - py O) * (py A - py O) - R_rad * R_rad)
        = (px O - ((1 - t) * px A + t * px B)) * (px O - ((1 - t) * px A + t * px B)) +
          (py O - ((1 - t) * py A + t * py B)) * (py O - ((1 - t) * py A + t * py B)) - R_rad * R_rad) by ring.
      lra. }
    pose proof (Hq t1 Hd1) as Hq1.
    pose proof (Hq t2 Hd2) as Hq2.
    pose proof (Hq t3 Hd3) as Hq3.
    destruct (Req_dec t1 t2) as [Heq|H12].
    + left. apply circ_fid_point_eq; [rewrite Hx1, Hx2 | rewrite Hy1, Hy2]; subst; reflexivity.
    + destruct (Req_dec t1 t3) as [Heq|H13].
      * right; left. apply circ_fid_point_eq; [rewrite Hx1, Hx3 | rewrite Hy1, Hy3]; subst; reflexivity.
      * right; right.
        assert (Hf12 : (t1 - t2) * (a * (t1 + t2) + b) = 0).
        { assert (Hid : (t1 - t2) * (a * (t1 + t2) + b) = (a * t1 * t1 + b * t1 + c) - (a * t2 * t2 + b * t2 + c)) by ring. lra. }
        assert (Hf13 : (t1 - t3) * (a * (t1 + t3) + b) = 0).
        { assert (Hid : (t1 - t3) * (a * (t1 + t3) + b) = (a * t1 * t1 + b * t1 + c) - (a * t3 * t3 + b * t3 + c)) by ring. lra. }
        apply Rmult_integral in Hf12; destruct Hf12 as [Hbad | Hs12]; [exfalso; apply H12; lra |].
        apply Rmult_integral in Hf13; destruct Hf13 as [Hbad | Hs13]; [exfalso; apply H13; lra |].
        assert (Ha23 : a * (t2 - t3) = 0) by lra.
        apply Rmult_integral in Ha23; destruct Ha23 as [Hbad | H23]; [contradiction |].
        assert (Heq23 : t2 = t3) by lra.
        apply circ_fid_point_eq; [rewrite Hx2, Hx3 | rewrite Hy2, Hy3]; subst; reflexivity.
Qed.

Lemma circ_fid_polyline_circle_card_bound :
  forall (segs : list (Point * Point)) (O : Point) (R_rad : R) (pts : list Point),
    NoDup pts ->
    (forall P, In P pts -> dist_sq O P = R_rad * R_rad) ->
    (forall P, In P pts -> on_polyline segs P) ->
    (length pts <= 2 * length segs)%nat.
Proof.
  induction segs as [| [A B] rest IH]; intros O R_rad pts Hnd Hcirc Hpoly.
  - destruct pts as [| p tl]; [simpl; lia |].
    exfalso. specialize (Hpoly p (or_introl eq_refl)). inversion Hpoly.
  - assert (Hsplit : exists on_hd on_tl : list Point,
      NoDup on_hd /\ NoDup on_tl /\
      (length pts <= length on_hd + length on_tl)%nat /\
      (forall P, In P on_hd -> In P pts /\ on_segment A B P) /\
      (forall P, In P on_tl -> In P pts /\ on_polyline rest P)).
    { clear IH Hcirc.
      revert Hnd Hpoly.
      induction pts as [| p tl IHtl]; intros Hnd Hpoly.
      - exists [], []. split; [apply NoDup_nil | split; [apply NoDup_nil | split; [simpl; lia | split; intros ? Hinv; inversion Hinv]]].
      - inversion Hnd as [| ? ? Hnot Hnd_tl]; subst.
        destruct (IHtl Hnd_tl (fun q Hq => Hpoly q (or_intror Hq)))
          as [oh [ot [Hnd_h [Hnd_t [Hlen [Hh Ht]]]]]].
        specialize (Hpoly p (or_introl eq_refl)).
        inversion Hpoly as [? ? Hseg | ? ? Hrest]; subst.
        + exists (p :: oh), ot.
          split; [| split; [| split; [| split]]].
          * apply NoDup_cons; [intro Hin; apply Hnot; exact (proj1 (Hh p Hin)) | exact Hnd_h].
          * exact Hnd_t.
          * simpl; lia.
          * intros q [Heq | Hin]; [subst; split; [left; reflexivity | exact Hseg] |].
            destruct (Hh q Hin); split; [right; assumption | assumption].
          * intros q Hin. destruct (Ht q Hin); split; [right; assumption | assumption].
        + exists oh, (p :: ot).
          split; [| split; [| split; [| split]]].
          * exact Hnd_h.
          * apply NoDup_cons; [intro Hin; apply Hnot; exact (proj1 (Ht p Hin)) | exact Hnd_t].
          * simpl; lia.
          * intros q Hin. destruct (Hh q Hin); split; [right; assumption | assumption].
          * intros q [Heq | Hin]; [subst; split; [left; reflexivity | exact Hrest] |].
            destruct (Ht q Hin); split; [right; assumption | assumption]. }
    destruct Hsplit as [on_hd [on_tl [Hnd_h [Hnd_t [Hlen [Hh Ht]]]]]].
    assert (Hhd_le2 : (length on_hd <= 2)%nat).
    { destruct on_hd as [| p1 [| p2 [| p3 tl']]]; try (simpl; lia).
      exfalso.
      inversion Hnd_h as [| ? ? Hn1 Hnd2]; subst.
      inversion Hnd2 as [| ? ? Hn2 Hnd3]; subst.
      destruct (Hh p1 (or_introl eq_refl)) as [Hi1 Hs1].
      destruct (Hh p2 (or_intror (or_introl eq_refl))) as [Hi2 Hs2].
      destruct (Hh p3 (or_intror (or_intror (or_introl eq_refl)))) as [Hi3 Hs3].
      destruct (circ_fid_segment_circle_at_most_two O A B p1 p2 p3 R_rad
                  Hs1 Hs2 Hs3 (Hcirc p1 Hi1) (Hcirc p2 Hi2) (Hcirc p3 Hi3))
        as [Heq | [Heq | Heq]].
      - apply Hn1; subst; left; reflexivity.
      - apply Hn1; subst; right; left; reflexivity.
      - apply Hn2; subst; left; reflexivity. }
    assert (Htl_le : (length on_tl <= 2 * length rest)%nat).
    { apply (IH O R_rad on_tl Hnd_t).
      - intros P HP; apply Hcirc; exact (proj1 (Ht P HP)).
      - intros P HP; exact (proj2 (Ht P HP)). }
    simpl length. lia.
Qed.

Lemma circ_fid_arc_point_injective :
  forall (O : Point) (R_rad alpha delta t1 t2 : R),
    0 < R_rad -> 0 < delta -> delta < PI ->
    alpha <= t1 <= alpha + delta ->
    alpha <= t2 <= alpha + delta ->
    arc_point O R_rad t1 = arc_point O R_rad t2 ->
    t1 = t2.
Proof.
  intros O R_rad alpha delta t1 t2 HR Hd Hpi [H1a H1b] [H2a H2b] Heq.
  unfold arc_point in Heq. injection Heq as Hx Hy.
  assert (Hc : cos t1 = cos t2) by nra.
  assert (Hs : sin t1 = sin t2) by nra.
  assert (Hcos_diff : cos (t1 - t2) = 1).
  { rewrite cos_minus, Hc, Hs. pose proof (sin2_cos2 t2) as Hsc. unfold Rsqr in Hsc. lra. }
  destruct (Rtotal_order t1 t2) as [Hlt | [Heq' | Hgt]].
  - exfalso.
    assert (Hpos : 0 < t2 - t1) by lra.
    assert (Hltpi : t2 - t1 < PI) by lra.
    assert (Hc1 : cos (t2 - t1) < 1).
    { rewrite <- cos_0. apply cos_decreasing_1; lra. }
    rewrite <- cos_neg in Hcos_diff.
    replace (- (t1 - t2)) with (t2 - t1) in Hcos_diff by ring.
    lra.
  - exact Heq'.
  - exfalso.
    assert (Hpos : 0 < t1 - t2) by lra.
    assert (Hltpi : t1 - t2 < PI) by lra.
    assert (Hc1 : cos (t1 - t2) < 1).
    { rewrite <- cos_0. apply cos_decreasing_1; lra. }
    lra.
Qed.

Lemma circ_fid_nodup_map_seq :
  forall (f : nat -> Point) (start len : nat),
    (forall i j, (start <= i < start + len)%nat ->
                 (start <= j < start + len)%nat ->
                 f i = f j -> i = j) ->
    NoDup (map f (seq start len)).
Proof.
  intros f start len. revert start.
  induction len as [| len' IH]; intros start Hinj.
  - simpl. constructor.
  - simpl. constructor.
    + intro Hin. apply in_map_iff in Hin.
      destruct Hin as [j [Hfj Hj]].
      apply in_seq in Hj.
      assert (Heq : j = start) by (apply Hinj; [lia | lia | exact Hfj]).
      lia.
    + apply IH. intros i j Hi Hj. apply Hinj; lia.
Qed.

Theorem no_finite_polyline_contains_arc :
  forall (O : Point) (R_rad alpha delta : R) (segs : list (Point * Point)),
    0 < R_rad -> 0 < delta -> delta < PI ->
    ~ (forall theta : R, alpha <= theta <= alpha + delta ->
         on_polyline segs (arc_point O R_rad theta)).
Proof.
  intros O R_rad alpha delta segs HR Hd Hpi Hcov.
  set (m := (2 * length segs + 1)%nat).
  set (sample := fun k : nat => arc_point O R_rad (alpha + INR k * (delta / INR m))).
  set (pts := map sample (seq 0 m)).
  assert (HmR : 0 < INR m) by (apply lt_0_INR; unfold m; lia).
  assert (Hangle_in : forall k, (k < m)%nat ->
    alpha <= alpha + INR k * (delta / INR m) <= alpha + delta).
  { intros k Hk.
    assert (Hk0 : 0 <= INR k) by apply pos_INR.
    assert (Hkm : INR k <= INR m) by (apply le_INR; lia).
    split.
    - assert (0 <= delta / INR m) by (apply circ_fid_div_le_0; lra). nra.
    - assert (INR k * (delta / INR m) <= INR m * (delta / INR m)).
      { apply Rmult_le_compat_r; [apply circ_fid_div_le_0; lra | exact Hkm]. }
      replace (INR m * (delta / INR m)) with delta in H by (field; lra).
      lra. }
  assert (Hnd : NoDup pts).
  { unfold pts. apply circ_fid_nodup_map_seq.
    intros i j Hi Hj Hij.
    unfold sample in Hij.
    pose proof (circ_fid_arc_point_injective O R_rad alpha delta
                  (alpha + INR i * (delta / INR m))
                  (alpha + INR j * (delta / INR m))
                  HR Hd Hpi (Hangle_in i ltac:(lia)) (Hangle_in j ltac:(lia)) Hij) as Heq.
    assert (Hstep : 0 < delta / INR m) by (apply Rdiv_lt_0_compat; lra).
    assert (Hir : INR i = INR j) by nra.
    apply INR_eq; exact Hir. }
  assert (Hcirc : forall P, In P pts -> dist_sq O P = R_rad * R_rad).
  { intros P HP. unfold pts in HP. apply in_map_iff in HP.
    destruct HP as [k [Hk _]]. subst P. unfold sample, arc_point, dist_sq; simpl.
    pose proof (sin2_cos2 (alpha + INR k * (delta / INR m))) as Hsc.
    unfold Rsqr in Hsc.
    set (c := cos (alpha + INR k * (delta / INR m))) in *.
    set (s := sin (alpha + INR k * (delta / INR m))) in *.
    nra. }
  assert (Hpoly : forall P, In P pts -> on_polyline segs P).
  { intros P HP. unfold pts in HP. apply in_map_iff in HP.
    destruct HP as [k [Hk Hin]]. apply in_seq in Hin.
    subst P. unfold sample. apply Hcov. apply Hangle_in; lia. }
  pose proof (circ_fid_polyline_circle_card_bound segs O R_rad pts Hnd Hcirc Hpoly) as Hcard.
  unfold pts in Hcard. rewrite length_map, length_seq in Hcard.
  unfold m in Hcard. lia.
Qed.

Corollary no_finite_polyline_equals_arc :
  forall (O : Point) (R_rad alpha delta : R) (segs : list (Point * Point)),
    0 < R_rad -> 0 < delta -> delta < PI ->
    ~ (forall X : Point,
         (exists theta : R, alpha <= theta <= alpha + delta /\ X = arc_point O R_rad theta)
         <-> on_polyline segs X).
Proof.
  intros O R_rad alpha delta segs HR Hd Hpi Heq.
  apply (no_finite_polyline_contains_arc O R_rad alpha delta segs HR Hd Hpi).
  intros theta Hth.
  apply Heq. exists theta; split; [exact Hth | reflexivity].
Qed.

(* ========================================================================== *)
(* §4  Certified Infrabel arc bounds (ERA ontology issue #48, EPSG:31370)     *)
(* ========================================================================== *)

Lemma circ_fid_INR_fact_S : forall n : nat,
  INR (fact (S n)) = INR (S n) * INR (fact n).
Proof. intro n. change (fact (S n)) with (S n * fact n)%nat. apply mult_INR. Qed.

Lemma circ_fid_INR_fact_values :
  INR (fact 0) = 1 /\ INR (fact 1) = 1 /\ INR (fact 2) = 2 /\
  INR (fact 3) = 6 /\ INR (fact 4) = 24 /\ INR (fact 5) = 120 /\
  INR (fact 6) = 720 /\ INR (fact 7) = 5040 /\ INR (fact 8) = 40320 /\
  INR (fact 9) = 362880.
Proof.
  repeat split; repeat rewrite circ_fid_INR_fact_S; change (fact 0) with 1%nat; simpl; lra.
Qed.

Lemma PI_bounds_314159 : 314159 / 100000 < PI /\ PI < 314160 / 100000.
Proof.
  pose proof PI_ge_2 as Hpi2.
  pose proof circ_fid_INR_fact_values as [_ [Hf1 [_ [Hf3 [_ [Hf5 [_ [Hf7 [_ Hf9]]]]]]]]].
  split.
  - assert (Hsin : sin (314159 / 600000) < sin (PI / 6)).
    { rewrite sin_PI6.
      pose proof (SIN (314159 / 600000) ltac:(lra) ltac:(lra)) as [_ Hub].
      unfold sin_ub, sin_approx, sin_term in Hub.
      cbn [sum_f_R0 Nat.mul Nat.add pow] in Hub.
      rewrite Hf1, Hf3, Hf5, Hf7, Hf9 in Hub.
      lra. }
    assert (Hlt : 314159 / 600000 < PI / 6).
    { apply sin_increasing_0; [lra | lra | lra | lra | exact Hsin]. }
    lra.
  - assert (Hsin : sin (PI / 6) < sin (314160 / 600000)).
    { rewrite sin_PI6.
      pose proof (SIN (314160 / 600000) ltac:(lra) ltac:(lra)) as [Hlb _].
      unfold sin_lb, sin_approx, sin_term in Hlb.
      cbn [sum_f_R0 Nat.mul Nat.add pow] in Hlb.
      rewrite Hf1, Hf3, Hf5, Hf7 in Hlb.
      lra. }
    assert (Hlt : PI / 6 < 314160 / 600000).
    { apply sin_increasing_0; [lra | lra | lra | lra | exact Hsin]. }
    lra.
Qed.

Definition infrabel_R : R := 1499999999979075 / 1000000000000.
Definition infrabel_delta_deg : R := 5023333327932 / 1000000000000.
Definition infrabel_delta : R := infrabel_delta_deg * PI / 180.

Definition infrabel_start : Point :=
  mkPoint (99399241533075896 / 1000000000000) (217417628958541696 / 1000000000000).

Definition infrabel_end : Point :=
  mkPoint (99288913853154008 / 1000000000000) (217346132423204777 / 1000000000000).

Definition infrabel_pub_center : Point :=
  mkPoint (100159039614490655 / 1000000000000) (216124297262720531 / 1000000000000).

(* Arc midpoint rounded to 6 decimal places (1 micrometre) in Lambert 72 metres. *)
Definition infrabel_mid_6dp : Point :=
  mkPoint (99343294022 / 1000000) (217383089989 / 1000000).

Definition infrabel_arc : CircularArc :=
  mkCircularArc infrabel_start infrabel_mid_6dp infrabel_end.

Theorem infrabel_arc_hypotheses_inhabited :
  0 < infrabel_R /\
  0 < infrabel_delta /\
  infrabel_delta < PI /\
  valid_arc infrabel_arc.
Proof.
  pose proof PI_bounds_314159 as [Hpi_lo Hpi_hi].
  unfold infrabel_R, infrabel_delta, infrabel_delta_deg,
         valid_arc, infrabel_arc, infrabel_start, infrabel_mid_6dp, infrabel_end; simpl.
  repeat split; lra.
Qed.

Lemma circ_fid_cos_bounds_small : forall x : R,
  0 <= x -> x <= 1 / 2 ->
  1 - x * x / 2 + x * x * x * x / 24 - x * x * x * x * x * x / 720 <= cos x /\
  cos x <= 1 - x * x / 2 + x * x * x * x / 24.
Proof.
  intros x Hx0 Hx1.
  pose proof PI_bounds_314159 as [Hpi_lo _].
  pose proof (COS x ltac:(lra) ltac:(lra)) as [Hlb Hub].
  pose proof circ_fid_INR_fact_values as [Hf0 [_ [Hf2 [_ [Hf4 [_ [Hf6 [_ [Hf8 _]]]]]]]]].
  unfold cos_lb, cos_ub, cos_approx, cos_term in Hlb, Hub.
  cbn [sum_f_R0 Nat.mul Nat.add pow] in Hlb, Hub.
  rewrite Hf0, Hf2, Hf4, Hf6 in Hlb; rewrite Hf0, Hf2, Hf4, Hf6, Hf8 in Hub.
  assert (Hx8 : 0 <= x * x * x * x * x * x * x * x) by nra.
  split.
  - lra.
  - assert (Hrem : x * x * x * x * x * x * x * x / 40320 <= x * x * x * x * x * x / 720).
    { assert (Hx6 : 0 <= x * x * x * x * x * x) by nra.
      assert (Hx2 : x * x <= 1 / 4) by nra.
      nra. }
    lra.
Qed.

Lemma circ_fid_infrabel_half_delta_bounds :
  438368 / 10000000 < infrabel_delta / 2 /\ infrabel_delta / 2 < 438370 / 10000000.
Proof.
  pose proof PI_bounds_314159 as [Hpi_lo Hpi_hi].
  unfold infrabel_delta, infrabel_delta_deg.
  split; lra.
Qed.

Theorem infrabel_single_chord_deviation_bounds :
  1441 / 1000 < infrabel_R * (1 - cos (infrabel_delta / 2)) /\
  infrabel_R * (1 - cos (infrabel_delta / 2)) < 14411 / 10000.
Proof.
  pose proof circ_fid_infrabel_half_delta_bounds as [Hlo Hhi].
  set (x := infrabel_delta / 2) in *.
  destruct (circ_fid_cos_bounds_small x ltac:(lra) ltac:(lra)) as [Hcl Hcu].
  unfold infrabel_R.
  assert (Hx2_lo : (438368 / 10000000) * (438368 / 10000000) < x * x) by nra.
  assert (Hx2_hi : x * x < (438370 / 10000000) * (438370 / 10000000)) by nra.
  assert (Hx4_hi : x * x * x * x < (438370 / 10000000) * (438370 / 10000000) *
                                    (438370 / 10000000) * (438370 / 10000000)) by nra.
  assert (Hx4_lo : (438368 / 10000000) * (438368 / 10000000) * (438368 / 10000000) * (438368 / 10000000) < x * x * x * x) by nra.
  assert (Hx6_hi : x * x * x * x * x * x < 1 / 100000000) by nra.
  split; lra.
Qed.

Lemma circ_fid_dev_antitone_n : forall (R_rad delta : R) (n m : nat),
  0 < R_rad -> 0 < delta -> delta < PI ->
  (1 <= n)%nat -> (n <= m)%nat ->
  R_rad * (1 - cos (delta / (2 * INR m))) <= R_rad * (1 - cos (delta / (2 * INR n))).
Proof.
  intros R_rad delta n m HR Hd Hpi Hn Hnm.
  assert (HnR : 1 <= INR n) by (apply le_INR in Hn; simpl in Hn; lra).
  assert (HnmR : INR n <= INR m) by (apply le_INR; exact Hnm).
  assert (Harg_le : delta / (2 * INR m) <= delta / (2 * INR n)).
  { unfold Rdiv. apply Rmult_le_compat_l; [lra |].
    apply Rinv_le_contravar; lra. }
  assert (Harg_m0 : 0 <= delta / (2 * INR m)) by (apply circ_fid_div_le_0; lra).
  assert (Harg_n0 : 0 <= delta / (2 * INR n)) by (apply circ_fid_div_le_0; lra).
  assert (Harg_mpi : delta / (2 * INR m) <= PI) by (apply circ_fid_le_div_l; [lra | nra]).
  assert (Harg_npi : delta / (2 * INR n) <= PI) by (apply circ_fid_le_div_l; [lra | nra]).
  pose proof (cos_decr_1 (delta / (2 * INR m)) (delta / (2 * INR n))
                Harg_m0 Harg_mpi Harg_n0 Harg_npi Harg_le) as Hc.
  nra.
Qed.

Theorem infrabel_1cm_segment_count :
  (forall n : nat, (1 <= n <= 12)%nat ->
     1 / 100 < infrabel_R * (1 - cos (infrabel_delta / (2 * INR n)))) /\
  (forall n : nat, (13 <= n)%nat ->
     infrabel_R * (1 - cos (infrabel_delta / (2 * INR n))) < 1 / 100).
Proof.
  pose proof infrabel_arc_hypotheses_inhabited as [HR [Hd [Hpi _]]].
  pose proof circ_fid_infrabel_half_delta_bounds as [Hlo Hhi].
  split.
  - intros n [Hn1 Hn12].
    assert (Hmono : infrabel_R * (1 - cos (infrabel_delta / (2 * INR 12)))
                    <= infrabel_R * (1 - cos (infrabel_delta / (2 * INR n)))).
    { apply circ_fid_dev_antitone_n; try assumption; lia. }
    set (x := infrabel_delta / (2 * INR 12)).
    assert (Hx_eq : x = (infrabel_delta / 2) / 12).
    { unfold x. replace (INR 12) with 12 by (simpl; lra). field. }
    assert (Hx_lo : 438368 / 120000000 < x) by lra.
    assert (Hx_hi : x < 438370 / 120000000) by lra.
    destruct (circ_fid_cos_bounds_small x ltac:(lra) ltac:(lra)) as [_ Hcu].
    assert (Hx2_lo : (438368 / 120000000) * (438368 / 120000000) < x * x) by nra.
    assert (Hx2_hi : x * x < 1 / 70000) by nra.
    assert (Hx4_hi : x * x * x * x < 1 / 4900000000) by nra.
    fold x in Hmono. unfold infrabel_R in *. lra.
  - intros n Hn13.
    assert (Hmono : infrabel_R * (1 - cos (infrabel_delta / (2 * INR n)))
                    <= infrabel_R * (1 - cos (infrabel_delta / (2 * INR 13)))).
    { apply circ_fid_dev_antitone_n; try assumption; lia. }
    set (x := infrabel_delta / (2 * INR 13)).
    assert (Hx_eq : x = (infrabel_delta / 2) / 13).
    { unfold x. replace (INR 13) with 13 by (simpl; lra). field. }
    assert (Hx_lo : 438368 / 130000000 < x) by lra.
    assert (Hx_hi : x < 438370 / 130000000) by lra.
    destruct (circ_fid_cos_bounds_small x ltac:(lra) ltac:(lra)) as [Hcl _].
    assert (Hx2_hi : x * x < (438370 / 130000000) * (438370 / 130000000)) by nra.
    assert (Hx4_lo : 0 < x * x * x * x) by nra.
    assert (Hx4_hi : x * x * x * x < 1 / 100000000) by nra.
    assert (Hx6_hi : x * x * x * x * x * x < 1 / 1000000000000) by nra.
    fold x in Hmono. unfold infrabel_R in *. lra.
Qed.

Theorem infrabel_1mm_segment_count :
  (forall n : nat, (1 <= n <= 37)%nat ->
     1 / 1000 < infrabel_R * (1 - cos (infrabel_delta / (2 * INR n)))) /\
  (forall n : nat, (38 <= n)%nat ->
     infrabel_R * (1 - cos (infrabel_delta / (2 * INR n))) < 1 / 1000).
Proof.
  pose proof infrabel_arc_hypotheses_inhabited as [HR [Hd [Hpi _]]].
  pose proof circ_fid_infrabel_half_delta_bounds as [Hlo Hhi].
  split.
  - intros n [Hn1 Hn37].
    assert (Hmono : infrabel_R * (1 - cos (infrabel_delta / (2 * INR 37)))
                    <= infrabel_R * (1 - cos (infrabel_delta / (2 * INR n)))).
    { apply circ_fid_dev_antitone_n; try assumption; lia. }
    set (x := infrabel_delta / (2 * INR 37)).
    assert (Hx_eq : x = (infrabel_delta / 2) / 37).
    { unfold x. replace (INR 37) with 37 by (simpl; lra). field. }
    assert (Hx_lo : 438368 / 370000000 < x) by lra.
    assert (Hx_hi : x < 438370 / 370000000) by lra.
    destruct (circ_fid_cos_bounds_small x ltac:(lra) ltac:(lra)) as [_ Hcu].
    assert (Hx2_lo : (438368 / 370000000) * (438368 / 370000000) < x * x) by nra.
    assert (Hx2_hi : x * x < 1 / 500000) by nra.
    assert (Hx4_hi : x * x * x * x < 1 / 250000000000) by nra.
    fold x in Hmono. unfold infrabel_R in *. lra.
  - intros n Hn38.
    assert (Hmono : infrabel_R * (1 - cos (infrabel_delta / (2 * INR n)))
                    <= infrabel_R * (1 - cos (infrabel_delta / (2 * INR 38)))).
    { apply circ_fid_dev_antitone_n; try assumption; lia. }
    set (x := infrabel_delta / (2 * INR 38)).
    assert (Hx_eq : x = (infrabel_delta / 2) / 38).
    { unfold x. replace (INR 38) with 38 by (simpl; lra). field. }
    assert (Hx_lo : 438368 / 380000000 < x) by lra.
    assert (Hx_hi : x < 438370 / 380000000) by lra.
    destruct (circ_fid_cos_bounds_small x ltac:(lra) ltac:(lra)) as [Hcl _].
    assert (Hx2_hi : x * x < (438370 / 380000000) * (438370 / 380000000)) by nra.
    assert (Hx4_lo : 0 < x * x * x * x) by nra.
    assert (Hx4_hi : x * x * x * x < 1 / 100000000000) by nra.
    assert (Hx6_hi : x * x * x * x * x * x < 1 / 100000000000000) by nra.
    fold x in Hmono. unfold infrabel_R in *. lra.
Qed.

Lemma circ_fid_dist_triangle_diff : forall A B C : Point,
  Rabs (dist A C - dist B C) <= dist A B.
Proof.
  intros A B C.
  assert (Htri : forall P Q R_pt : Point, dist P R_pt <= dist P Q + dist Q R_pt).
  { intros P Q R_pt.
    unfold dist, dist_sq.
    set (x1 := px P - px Q). set (y1 := py P - py Q).
    set (x2 := px Q - px R_pt). set (y2 := py Q - py R_pt).
    replace (px P - px R_pt) with (x1 + x2) by (unfold x1, x2; ring).
    replace (py P - py R_pt) with (y1 + y2) by (unfold y1, y2; ring).
    assert (Hs1 : 0 <= sqrt (x1 * x1 + y1 * y1)) by apply sqrt_pos.
    assert (Hs2 : 0 <= sqrt (x2 * x2 + y2 * y2)) by apply sqrt_pos.
    rewrite <- (sqrt_square (sqrt (x1 * x1 + y1 * y1) + sqrt (x2 * x2 + y2 * y2))); [| lra].
    apply sqrt_le_1_alt.
    assert (Hexp : (sqrt (x1 * x1 + y1 * y1) + sqrt (x2 * x2 + y2 * y2)) *
                   (sqrt (x1 * x1 + y1 * y1) + sqrt (x2 * x2 + y2 * y2))
                   = (x1 * x1 + y1 * y1) + (x2 * x2 + y2 * y2)
                     + 2 * sqrt ((x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2))).
    { rewrite sqrt_mult; [| nra | nra].
      assert (Hq1 : sqrt (x1 * x1 + y1 * y1) * sqrt (x1 * x1 + y1 * y1) = x1 * x1 + y1 * y1)
        by (apply sqrt_sqrt; nra).
      assert (Hq2 : sqrt (x2 * x2 + y2 * y2) * sqrt (x2 * x2 + y2 * y2) = x2 * x2 + y2 * y2)
        by (apply sqrt_sqrt; nra).
      nra. }
    rewrite Hexp.
    assert (Hcs : x1 * x2 + y1 * y2 <= sqrt ((x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2))).
    { destruct (Rle_dec (x1 * x2 + y1 * y2) 0) as [Hn|Hp].
      - pose proof (sqrt_pos ((x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2))). lra.
      - rewrite <- (sqrt_square (x1 * x2 + y1 * y2)); [| lra].
        apply sqrt_le_1_alt.
        assert (Hlag : (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) - (x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2) = (x1 * y2 - x2 * y1) * (x1 * y2 - x2 * y1)) by ring.
        pose proof (Rle_0_sqr (x1 * y2 - x2 * y1)) as Hs; unfold Rsqr in Hs; lra. }
    nra. }
  assert (Hsym : dist B A = dist A B).
  { unfold dist, dist_sq. f_equal. ring. }
  pose proof (Htri A B C) as H1.
  pose proof (Htri B A C) as H2.
  rewrite Hsym in H2.
  apply Rabs_le; lra.
Qed.

Theorem infrabel_rounded_midpoint_circle_bounds :
  dist (arc_center infrabel_arc) infrabel_pub_center < 2 / 10000 /\
  Rabs (arc_radius infrabel_arc - infrabel_R) < 2 / 10000.
Proof.
  pose proof infrabel_arc_hypotheses_inhabited as [_ [_ [_ Hv]]].
  pose proof (arc_center_equidistant infrabel_arc Hv) as [Hcm Hce].
  set (O := arc_center infrabel_arc) in *.
  set (C := infrabel_pub_center) in *.
  set (S := infrabel_start) in *.
  set (M := infrabel_mid_6dp) in *.
  set (E := infrabel_end) in *.
  set (dx := px O - px C).
  set (dy := py O - py C).
  assert (Hlin1 : 2 * ((px M - px S) * dx + (py M - py S) * dy)
                  = dist_sq C M - dist_sq C S).
  { unfold dx, dy, dist_sq in *.
    assert (Hid :
      2 * ((px M - px S) * (px O - px C) + (py M - py S) * (py O - py C))
      = ((px C - px M) * (px C - px M) + (py C - py M) * (py C - py M)
         - ((px C - px S) * (px C - px S) + (py C - py S) * (py C - py S)))
      - ((px O - px M) * (px O - px M) + (py O - py M) * (py O - py M)
         - ((px O - px S) * (px O - px S) + (py O - py S) * (py O - py S)))) by ring.
    change (dist_sq O S = dist_sq O M) in Hcm.
    unfold dist_sq in Hcm. lra. }
  assert (Hlin2 : 2 * ((px E - px S) * dx + (py E - py S) * dy)
                  = dist_sq C E - dist_sq C S).
  { unfold dx, dy, dist_sq in *.
    assert (Hid :
      2 * ((px E - px S) * (px O - px C) + (py E - py S) * (py O - py C))
      = ((px C - px E) * (px C - px E) + (py C - py E) * (py C - py E)
         - ((px C - px S) * (px C - px S) + (py C - py S) * (py C - py S)))
      - ((px O - px E) * (px O - px E) + (py O - py E) * (py O - py E)
         - ((px O - px S) * (px O - px S) + (py O - py S) * (py O - py S)))) by ring.
    change (dist_sq O S = dist_sq O E) in Hce.
    unfold dist_sq in Hce. lra. }
  unfold S, M, E, C, dist_sq, infrabel_start, infrabel_mid_6dp, infrabel_end,
         infrabel_pub_center in Hlin1, Hlin2; simpl in Hlin1, Hlin2.
  assert (Hdx : Rabs dx < 11 / 100000) by (apply Rabs_def1; lra).
  assert (Hdy : Rabs dy < 16 / 100000) by (apply Rabs_def1; lra).
  assert (HdistOC : dist O C < 195 / 1000000).
  { unfold dist.
    rewrite <- (sqrt_square (195 / 1000000)); [| lra].
    apply sqrt_lt_1_alt.
    unfold dist_sq.
    split; [apply Rplus_le_le_0_compat; apply Rle_0_sqr |].
    apply Rabs_def2 in Hdx; apply Rabs_def2 in Hdy.
    unfold dx, dy in Hdx, Hdy. nra. }
  split; [lra |].
  assert (HdistCS : Rabs (dist C S - infrabel_R) < 1 / 1000000).
  { assert (Hr2_lo : (infrabel_R - 1 / 1000000) * (infrabel_R - 1 / 1000000) < dist_sq C S).
    { unfold dist_sq, C, S, infrabel_pub_center, infrabel_start, infrabel_R; simpl; lra. }
    assert (Hr2_hi : dist_sq C S < (infrabel_R + 1 / 1000000) * (infrabel_R + 1 / 1000000)).
    { unfold dist_sq, C, S, infrabel_pub_center, infrabel_start, infrabel_R; simpl; lra. }
    unfold dist.
    apply Rabs_def1.
    - assert (H1 : sqrt (dist_sq C S) < infrabel_R + 1 / 1000000).
      { rewrite <- (sqrt_square (infrabel_R + 1 / 1000000)); [| unfold infrabel_R; lra].
        apply sqrt_lt_1_alt. split; [unfold dist_sq; apply Rplus_le_le_0_compat; apply Rle_0_sqr | exact Hr2_hi]. }
      lra.
    - assert (H2 : infrabel_R - 1 / 1000000 < sqrt (dist_sq C S)).
      { rewrite <- (sqrt_square (infrabel_R - 1 / 1000000)); [| unfold infrabel_R; lra].
        apply sqrt_lt_1_alt. split; [unfold infrabel_R; nra | exact Hr2_lo]. }
      lra. }
  pose proof (circ_fid_dist_triangle_diff O C S) as Htri.
  assert (Hrad : arc_radius infrabel_arc = dist O S).
  { unfold arc_radius, O, S, infrabel_arc; simpl; reflexivity. }
  rewrite Hrad.
  apply Rabs_def2 in HdistCS; unfold Rabs in Htri; destruct Rcase_abs in Htri; apply Rabs_def1; lra.
Qed.

(* ========================================================================== *)
(* Axiom audit.  3-axiom (Stdlib Reals only; no classic, no Admitted).        *)
(* ========================================================================== *)

Print Assumptions circle_center_unique.
Print Assumptions three_noncollinear_unique_circle.
Print Assumptions arc_point_dist_to_chord_exact.
Print Assumptions arc_to_chord_max_deviation.
Print Assumptions n_equal_chords_max_deviation.
Print Assumptions no_finite_polyline_contains_arc.
Print Assumptions no_finite_polyline_equals_arc.
Print Assumptions infrabel_arc_hypotheses_inhabited.
Print Assumptions infrabel_single_chord_deviation_bounds.
Print Assumptions infrabel_1cm_segment_count.
Print Assumptions infrabel_1mm_segment_count.
Print Assumptions infrabel_rounded_midpoint_circle_bounds.
