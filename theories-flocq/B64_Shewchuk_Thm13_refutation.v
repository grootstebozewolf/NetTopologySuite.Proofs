(* ============================================================================
   NetTopologySuite.Proofs.Flocq.B64_Shewchuk_Thm13_refutation
   ----------------------------------------------------------------------------
   Kernel refutation of `fast_expansion_sum_strong_nonoverlap_headline`
   (Orient_b64_expansion.v).  B64_Shewchuk_Thm13_counterexample.v proved the
   inputs valid and the expected output invalid; this file proves that the
   actual algorithm, sorting included, returns that output on those inputs
   and that the same inputs satisfy `fast_expansion_sum_safe`.

   This refutes the corpus's half-ulp headline only.  It does not refute
   Shewchuk 1997 Theorem 13, whose strongly nonoverlapping condition is
   weaker.

   NTS / JTS COUNTERPART.  None in-library: JTS and NTS compute robust
   orientation with double-double arithmetic (`CGAlgorithmsDD`, `DD`), not
   with Shewchuk expansions.  This lane concerns the corpus's exact
   orientation (Orient_b64_expansion.v), the predicate behind
   `Orientation.Index`.

   topic: binary64
   claimId: shewchuk-strong-nonoverlap-qex
   witness: shewchuk_257_witness

   Author: NetTopologySuite.Proofs contributors
   License: BSD-3-Clause (see LICENSE)
   AI assistance disclosure: AI-drafted, human review pending.
     Assisted-by: Grok Bot
   ========================================================================== *)

From Stdlib Require Import Reals ZArith Lia Lra List.
From Flocq Require Import IEEE754.Binary Core.
From NTS.Proofs.Flocq Require Import Validate_binary64 B64_Expansion
     B64_Expansion_Shewchuk B64_FastExpansionSum B64_FastExpansionSum_Shewchuk
     B64_Shewchuk_Thm13_counterexample B64_Priest_FES_counterexample
     B64_Pff_bridge B64_CarryCleanAlgo B64_CarryCleanCore Orient_b64_expansion.
Import ListNotations.
Local Open Scope R_scope.

Lemma shewchuk_257_magnitudes :
  Rabs (Binary.B2R prec emax b1) = bpow radix2 0 /\
  Rabs (Binary.B2R prec emax bneg) = bpow radix2 60 - bpow radix2 8 /\
  Rabs (Binary.B2R prec emax b2p60) = bpow radix2 60.
Proof.
  rewrite b1_R, bneg_R, b2p60_R.
  pose proof (bpow_lt radix2 8 60 ltac:(lia)).
  repeat split.
  - apply Rabs_pos_eq, bpow_ge_0.
  - rewrite Rabs_left by lra. ring.
  - apply Rabs_pos_eq, bpow_ge_0.
Qed.

Lemma shewchuk_257_sort : sort_by_abs (e_in ++ f_in) = [b1; bneg; b2p60].
Proof.
  destruct shewchuk_257_magnitudes as (H1 & Hn & H60).
  pose proof (bpow_le radix2 0 8 ltac:(lia)) as A.
  pose proof (bpow_lt radix2 9 60 ltac:(lia)) as C.
  pose proof (bpow_gt_0 radix2 8) as D.
  pose proof (bpow_dbl 8) as F.
  change (8 + 1)%Z with 9%Z in F.
  assert (L1 : Rabs (Binary.B2R prec emax b1) <= Rabs (Binary.B2R prec emax bneg)).
  { rewrite H1, Hn. nra. }
  assert (L2 : Rabs (Binary.B2R prec emax b1) < Rabs (Binary.B2R prec emax b2p60)).
  { rewrite H1, H60. lra. }
  assert (L3 : Rabs (Binary.B2R prec emax bneg) < Rabs (Binary.B2R prec emax b2p60)).
  { rewrite Hn, H60. lra. }
  unfold e_in, f_in. cbn [app sort_by_abs insert_by_abs].
  destruct (Rle_dec (Rabs (Binary.B2R prec emax b1))
                    (Rabs (Binary.B2R prec emax bneg))) as [_ | N1]; [| contradiction (N1 L1)].
  cbn [insert_by_abs].
  destruct (Rle_dec (Rabs (Binary.B2R prec emax b2p60))
                    (Rabs (Binary.B2R prec emax b1))) as [N2 | _]; [ lra | ].
  cbn [insert_by_abs].
  destruct (Rle_dec (Rabs (Binary.B2R prec emax b2p60))
                    (Rabs (Binary.B2R prec emax bneg))) as [N3 | _]; [ lra | ].
  reflexivity.
Qed.

Theorem shewchuk_257_output :
  fast_expansion_sum e_in f_in = [b256; bposzero; b1].
Proof.
  apply map_B2FF_inj.
  unfold fast_expansion_sum. rewrite shewchuk_257_sort.
  vm_compute. reflexivity.
Qed.

Theorem shewchuk_257_safe : fast_expansion_sum_safe e_in f_in.
Proof.
  destruct shewchuk_257_magnitudes as (H1 & Hn & H60).
  pose proof (bpow_le radix2 0 60 ltac:(lia)) as A.
  pose proof (bpow_le radix2 60 (emax - 4) ltac:(unfold emax; lia)) as B.
  pose proof (bpow_gt_0 radix2 8) as C.
  assert (Hfirst : b64_plus bneg b1 = bneg).
  { apply Binary.B2FF_inj. vm_compute. reflexivity. }
  unfold fast_expansion_sum_safe. rewrite shewchuk_257_sort.
  cbn [b64_grow_expansion_aux_safe]. rewrite Hfirst.
  split; [| split; [| exact I]];
    (apply b64_TwoSum_safe_bound; try reflexivity; rewrite ?H1, ?Hn, ?H60; lra).
Qed.

Theorem shewchuk_257_witness :
  fast_expansion_sum_safe e_in f_in /\
  nonoverlap_shewchuk e_in /\
  nonoverlap_shewchuk f_in /\
  compress (fast_expansion_sum e_in f_in) = [b256; b1] /\
  ~ nonoverlap_shewchuk (fast_expansion_sum e_in f_in).
Proof.
  assert (Hc : compress (fast_expansion_sum e_in f_in) = [b256; b1]).
  { rewrite shewchuk_257_output. cbn [compress].
    rewrite b256_R, b1_R.
    rewrite (Rcompare_Gt (bpow radix2 8) 0) by apply bpow_gt_0.
    rewrite (Rcompare_Gt (bpow radix2 0) 0) by apply bpow_gt_0.
    assert (Hz : Binary.B2R prec emax bposzero = 0) by reflexivity.
    rewrite Hz, Rcompare_Eq by reflexivity.
    reflexivity. }
  refine (conj shewchuk_257_safe (conj e_nonoverlap (conj f_nonoverlap (conj Hc _)))).
  intro Hbad.
  apply strict_succ_b64_256_1_false.
  unfold nonoverlap_shewchuk in Hbad.
  rewrite Hc in Hbad.
  exact (proj1 Hbad).
Qed.

(* QEX: all premises of the headline hold on this pair, and its conclusion fails. *)
Theorem fast_expansion_sum_strong_nonoverlap_headline_false :
  ~ fast_expansion_sum_strong_nonoverlap_headline.
Proof.
  intro H.
  destruct shewchuk_257_witness as (Hs & He & Hf & _ & Hout).
  exact (Hout (H e_in f_in Hs He Hf)).
Qed.

Print Assumptions shewchuk_257_magnitudes.
Print Assumptions shewchuk_257_sort.
Print Assumptions shewchuk_257_output.
Print Assumptions shewchuk_257_safe.
Print Assumptions shewchuk_257_witness.
Print Assumptions fast_expansion_sum_strong_nonoverlap_headline_false.
