(* ============================================================================
   NetTopologySuite.Proofs.CircularCookArcArcZ
   ----------------------------------------------------------------------------
   Exact three-point-arc × three-point-arc classifier + named-root hen mint.

   I_arc_arc_z classifies the arc through A1, M1, C1 against the arc through
   A2, M2, C2. It is the arc × arc sibling of CircularCookLineArcZ.I_line_arc_z
   and an extractable seam in the shape of CircularCookZ.I_circles_z; not
   glossary 𝓘 (no parameter is produced; hens 0/1 are birth certificates).

       I_arc_arc : Hit2 | Hit1 (named root) | Touch | Empty | Cocircular | Decline

   I_circles_z cannot decide three-point arcs: it takes integer centres and
   integer radii, while a three-point arc has centre N/D and an irrational
   radius in general. This module works with squared quantities only.

   Scaling. With D_i = zarc_D A_i M_i C_i and N_i = D_i · O_i ∈ ℤ²,
     E   = D1·N2 − D2·N1           = D1 D2 (O2 − O1)
     ρ_i = |D_i A_i − N_i|² · D_j²  = (D1 D2)² r_i²
     d̃   = |E|²                    = (D1 D2)² |O2 − O1|²
   so the circle-circle decision is a comparison of integers:
     w = d̃ − ρ1 − ρ2,   Q = 4 ρ1 ρ2 − w²
     Q < 0  ⇒ Empty,   Q = 0 ⇒ tangent,   Q > 0 ⇒ two radical points.
   The radical points are p± with
     T · p± = P0 ± √Q · V,   T = 2 d̃ D1 D2,
     P0 = 2 d̃ D2 N1 + (d̃ + ρ1 − ρ2) E,   V = E⊥ = (−E_y, E_x),
   so p+ lies to the left of O1 → O2. A point of circle i lies on arc i iff
   it is on the same side of chord A_i–C_i as M_i, or is A_i / C_i (the test
   on_span_b of CircularCookLineArcZ). That side function is affine, so its
   sign at p± is sgn(T) · sgn(u ± v √Q), decided by comp_sign_lin_rad with
   u² vs Q v². An exact zero names an endpoint; A_i vs C_i is decided the same
   way on the dot product along C_i − A_i. No square root, no atan2.

   Cocircular is "same circle" (E = 0 and ρ1 = ρ2): the overlap of two arcs of
   one circle is not a point set of size ≤ 2 and is left to the caller.
   Concentric circles of different radius are Empty. Decline is degenerate
   input only: D1 = 0 or D2 = 0 (collinear or coincident controls, which
   includes the SQL/MM full circle A = C).

   Scope. Classifier + locked vm_compute witnesses. The ℚ twin, the partition
   theorem and the ℚ→ℝ soundness bridge (as for I_line_arc_z) are named next
   steps, not claimed here.

   WITNESS topic: overlay · claimId: 0007-arc-arc-z · witness: 0007-arc-arc-z-locked
   board: ADR-0007
   0-axiom (Z only). No Admitted / Axiom / Parameter.

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted, human-reviewed.
     Assisted-by: Claude
   ========================================================================== *)

From Stdlib Require Import ZArith Bool.
From NTS.Proofs Require Import CircularCookZ CircularCookLineArcZ.
Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* Result vocabulary.                                                          *)
(* -------------------------------------------------------------------------- *)

Record ArcPairTag : Type := mkArcPairTag { at_first : ArcEndTag; at_second : ArcEndTag }.

Definition tag_aa_interior : ArcPairTag := mkArcPairTag ArcInterior ArcInterior.

Inductive IAAResult : Type :=
| IAAHit2  (h_plus h_minus : HenZ) (tag_plus tag_minus : ArcPairTag)
| IAAHit1  (r : RadicalRoot) (h : HenZ) (tag : ArcPairTag)
| IAATouch (h : HenZ) (tag : ArcPairTag)
| IAAEmpty
| IAACocircular
| IAADecline.

(* -------------------------------------------------------------------------- *)
(* Sign helpers.                                                               *)
(* -------------------------------------------------------------------------- *)

Definition cmp_mul (a b : comparison) : comparison :=
  match a, b with
  | Eq, _ | _, Eq => Eq
  | Gt, s => s
  | Lt, s => CompOpp s
  end.

(* Sign of u + s·v·√Q (s = Gt for the plus root, Lt for the minus root).
   At Q = 0 the radical term vanishes: comp_sign_lin_rad assumes √Q > 0 when
   u = 0, so the tangent point is decided by sgn u alone. *)
Definition sgn_lin_rad (s : comparison) (u v Q : Z) : comparison :=
  if Q =? 0 then zsgn u
  else comp_sign_lin_rad (zsgn u) (cmp_mul s (zsgn v)) (Z.compare (u * u) (Q * v * v)).

(* -------------------------------------------------------------------------- *)
(* Per-arc membership and endpoint tag of a radical point T·p = P0 + s√Q·V.    *)
(* -------------------------------------------------------------------------- *)

Definition arc_side_at (A C : ZPt) (s : comparison) (T P0x P0y Vx Vy Q : Z) : comparison :=
  let ex := zx C - zx A in let ey := zy C - zy A in
  let u := ex * (P0y - T * zy A) - (P0x - T * zx A) * ey in
  let v := ex * Vy - Vx * ey in
  cmp_mul (zsgn T) (sgn_lin_rad s u v Q).

Definition arc_along_at (A C : ZPt) (s : comparison) (T P0x P0y Vx Vy Q : Z) : comparison :=
  let ex := zx C - zx A in let ey := zy C - zy A in
  let u := ex * (P0x - T * zx A) + ey * (P0y - T * zy A) in
  let v := ex * Vx + ey * Vy in
  cmp_mul (zsgn T) (sgn_lin_rad s u v Q).

Definition arc_end_tag (A C : ZPt) (sg : comparison) (s : comparison)
    (T P0x P0y Vx Vy Q : Z) : ArcEndTag :=
  match sg with
  | Eq => match arc_along_at A C s T P0x P0y Vx Vy Q with
          | Eq => ArcAtStart
          | _ => ArcAtEnd
          end
  | _ => ArcInterior
  end.

(* -------------------------------------------------------------------------- *)
(* The classifier.                                                             *)
(* -------------------------------------------------------------------------- *)

Definition arc_N (A M C : ZPt) : Z * Z :=
  let ax := zx A in let ay := zy A in
  let mx := zx M in let my := zy M in
  let cx := zx C in let cy := zy C in
  let na := ax*ax + ay*ay in let nm := mx*mx + my*my in let nc := cx*cx + cy*cy in
  (na*(my - cy) + nm*(cy - ay) + nc*(ay - my),
   na*(cx - mx) + nm*(ax - cx) + nc*(mx - ax)).

Definition I_arc_arc_z (A1 M1 C1 A2 M2 C2 : ZPt) : IAAResult :=
  let D1 := zarc_D A1 M1 C1 in
  let D2 := zarc_D A2 M2 C2 in
  if (D1 =? 0) || (D2 =? 0) then IAADecline else
  let (N1x, N1y) := arc_N A1 M1 C1 in
  let (N2x, N2y) := arc_N A2 M2 C2 in
  let Ex := D1 * N2x - D2 * N1x in
  let Ey := D1 * N2y - D2 * N1y in
  let k1x := D1 * zx A1 - N1x in let k1y := D1 * zy A1 - N1y in
  let k2x := D2 * zx A2 - N2x in let k2y := D2 * zy A2 - N2y in
  let rho1 := (k1x*k1x + k1y*k1y) * (D2*D2) in
  let rho2 := (k2x*k2x + k2y*k2y) * (D1*D1) in
  let dt := Ex*Ex + Ey*Ey in
  if dt =? 0 then (if rho1 =? rho2 then IAACocircular else IAAEmpty) else
  let w := dt - rho1 - rho2 in
  let Q := 4 * rho1 * rho2 - w * w in
  if Q <? 0 then IAAEmpty else
  let T := 2 * dt * D1 * D2 in
  let P0x := 2 * dt * D2 * N1x + (dt + rho1 - rho2) * Ex in
  let P0y := 2 * dt * D2 * N1y + (dt + rho1 - rho2) * Ey in
  let Vx := - Ey in let Vy := Ex in
  let sM1 := zsgn (zcross A1 C1 M1) in
  let sM2 := zsgn (zcross A2 C2 M2) in
  let side1 s := arc_side_at A1 C1 s T P0x P0y Vx Vy Q in
  let side2 s := arc_side_at A2 C2 s T P0x P0y Vx Vy Q in
  let keep s := on_span_b (side1 s) sM1 && on_span_b (side2 s) sM2 in
  let tag s := mkArcPairTag (arc_end_tag A1 C1 (side1 s) s T P0x P0y Vx Vy Q)
                            (arc_end_tag A2 C2 (side2 s) s T P0x P0y Vx Vy Q) in
  if Q =? 0 then
    (if keep Gt then IAATouch hen_plus (tag Gt) else IAAEmpty)
  else
    match keep Gt, keep Lt with
    | true, true => IAAHit2 hen_plus hen_minus (tag Gt) (tag Lt)
    | true, false => IAAHit1 RootPlus hen_plus (tag Gt)
    | false, true => IAAHit1 RootMinus hen_minus (tag Lt)
    | false, false => IAAEmpty
    end.

(* -------------------------------------------------------------------------- *)
(* Locked witnesses (vm_compute).                                              *)
(* -------------------------------------------------------------------------- *)

Definition zp' (x y : Z) : ZPt := mkZPt x y.

(* Circle (0,0) r = 5: upper U, lower L semicircles. *)
Definition aU_A := zp' (-5) 0.  Definition aU_M := zp' 0 5.     Definition aU_C := zp' 5 0.
Definition aL_A := zp' 5 0.     Definition aL_M := zp' 0 (-5).  Definition aL_C := zp' (-5) 0.
(* Circle (7,0) r = 5, upper semicircle. *)
Definition a7_A := zp' 2 0.     Definition a7_M := zp' 7 5.     Definition a7_C := zp' 12 0.
(* Circle (10,0) r = 5, upper semicircle (external kiss with U at (5,0)). *)
Definition a10_A := zp' 5 0.    Definition a10_M := zp' 10 5.   Definition a10_C := zp' 15 0.
(* Circle (3,0) r = 2, upper semicircle (internal kiss with U at (5,0)). *)
Definition a3_A := zp' 1 0.     Definition a3_M := zp' 3 2.     Definition a3_C := zp' 5 0.
(* Circle (0,5) r = 5, lower semicircle through (0,0). *)
Definition aV_A := zp' (-5) 5.  Definition aV_M := zp' 0 0.     Definition aV_C := zp' 5 5.
(* Circle (0,0) r = 3 (concentric with U), upper semicircle. *)
Definition aS_A := zp' (-3) 0.  Definition aS_M := zp' 0 3.     Definition aS_C := zp' 3 0.

(* WITNESS {"claimId":"0007-arc-arc-z","topic":"overlay","lemma":"aa_Z01","title":"Arc × arc exact classifier: two upper semicircles of r = 5 at (0,0) and (7,0) meet only at the plus root","file":"theories/CircularCookArcArcZ.v","witness":"0007-arc-arc-z-locked","board":"ADR-0007"} *)
Lemma aa_Z01 : I_arc_arc_z aU_A aU_M aU_C a7_A a7_M a7_C
             = IAAHit1 RootPlus hen_plus tag_aa_interior.
Proof. vm_compute. reflexivity. Qed.

(* Lower semicircle of (0,0) holds only the minus root, which the upper arc of
   (7,0) misses. *)
Lemma aa_Z02 : I_arc_arc_z aL_A aL_M aL_C a7_A a7_M a7_C = IAAEmpty.
Proof. vm_compute. reflexivity. Qed.

(* Both radical points (±√18.75, 2.5) lie on U and on the lower arc of (0,5).
   O1 → O2 points up, so the plus root is the left one, x < 0. *)
Lemma aa_Z03 : I_arc_arc_z aU_A aU_M aU_C aV_A aV_M aV_C
             = IAAHit2 hen_plus hen_minus tag_aa_interior tag_aa_interior.
Proof. vm_compute. reflexivity. Qed.

(* External kiss at (5,0): the end of U, the start of the (10,0) arc. *)
Lemma aa_Z04 : I_arc_arc_z aU_A aU_M aU_C a10_A a10_M a10_C
             = IAATouch hen_plus (mkArcPairTag ArcAtEnd ArcAtStart).
Proof. vm_compute. reflexivity. Qed.

(* Internal kiss at (5,0): the end of both arcs. *)
Lemma aa_Z05 : I_arc_arc_z aU_A aU_M aU_C a3_A a3_M a3_C
             = IAATouch hen_plus (mkArcPairTag ArcAtEnd ArcAtEnd).
Proof. vm_compute. reflexivity. Qed.

(* Same circle. *)
Lemma aa_Z06 : I_arc_arc_z aU_A aU_M aU_C aL_A aL_M aL_C = IAACocircular.
Proof. vm_compute. reflexivity. Qed.

(* Concentric, different radius. *)
Lemma aa_Z07 : I_arc_arc_z aU_A aU_M aU_C aS_A aS_M aS_C = IAAEmpty.
Proof. vm_compute. reflexivity. Qed.

(* Disjoint circles. *)
Lemma aa_Z08 : I_arc_arc_z aU_A aU_M aU_C (zp' 20 0) (zp' 25 5) (zp' 30 0) = IAAEmpty.
Proof. vm_compute. reflexivity. Qed.

(* Collinear controls on either side. *)
Lemma aa_Z09a : I_arc_arc_z (zp' 0 0) (zp' 1 0) (zp' 2 0) aU_A aU_M aU_C = IAADecline.
Proof. vm_compute. reflexivity. Qed.
Lemma aa_Z09b : I_arc_arc_z aU_A aU_M aU_C (zp' 5 0) (zp' (-5) 0) (zp' 5 0) = IAADecline.
Proof. vm_compute. reflexivity. Qed.

(* Swapping the arcs keeps Hit1 and moves the surviving point to the other
   side of the reversed centre line: plus becomes minus. *)
Lemma aa_Z01_swap : I_arc_arc_z a7_A a7_M a7_C aU_A aU_M aU_C
                  = IAAHit1 RootMinus hen_minus tag_aa_interior.
Proof. vm_compute. reflexivity. Qed.

(* Reversing an arc (A,M,C) → (C,M,A) keeps the class; only end tags swap. *)
Lemma aa_Z04_rev : I_arc_arc_z aU_C aU_M aU_A a10_A a10_M a10_C
                 = IAATouch hen_plus (mkArcPairTag ArcAtStart ArcAtStart).
Proof. vm_compute. reflexivity. Qed.

(* Two consecutive arcs of one CircularString meeting at a shared vertex and
   crossing nowhere else: the joint is a tagged root, not an interior one. *)
Lemma aa_Z10_joint : I_arc_arc_z (zp' 0 0) (zp' 1 1) (zp' 2 0) (zp' 2 0) (zp' 3 (-1)) (zp' 4 0)
                   = IAATouch hen_plus (mkArcPairTag ArcAtEnd ArcAtStart).
Proof. vm_compute. reflexivity. Qed.
