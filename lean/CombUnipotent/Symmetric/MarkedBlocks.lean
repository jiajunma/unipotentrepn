import CombUnipotent.Symmetric.MarkedPeriods
import CombUnipotent.CountingProof.UnitaryRows

/-!
# The two actual determinant sheets in the type A period tests

The bit on each block comes from the original group in (6.16). We compare
it to the block labels in (6.19) before applying the arithmetic criteria.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open BMSZ.TypeA BMSZ.Orbit Roots Standard.UnitaryBlocks
open scoped Classical

variable {xs : DualPart} {cv : Bool} {z : Signs}

theorem bad_tag_bit (cv : Bool) (xs : DualPart) :
    goodBit (badRankA xs (unitaryLabel cv)) (unitaryLabel (badTag cv xs).1) =
      goodBit xs.sum (unitaryLabel cv) := by
  rw [bad_tag]
  exact (badLabel_parity_iff (admissible_unitary _ cv)).mpr
    (Or.inl (by cases cv <;> simp [unitaryLabel]))

theorem good_tag_bit (h : URelevant cv xs z) :
    goodBit (goodRankA xs (unitaryLabel cv)) (unitaryLabel (goodTag cv xs z).1) =
      goodBit xs.sum (unitaryLabel cv) := by
  rw [good_tag h]
  exact goodLabel_parity (admissible_unitary _ cv)

theorem odd_cover_excluded (hs : xs.sum % 2 = 1) (z : Signs) :
    ¬URelevant true xs z ∧ ¬Nonempty {x : Marked (badRankA xs .cover) // x.perfect} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := ((unitary_relevance_iff ..).mp h).1
    simp [hs] at this
  · obtain ⟨t, ht⟩ := perfect_iff_even.mp h
    have ho : badRankA xs .cover % 2 = 1 := odd_cover xs hs
    omega

/-- The block ranks may be zero. No positivity or multiplicity test on the
rows is needed at this stage. -/
theorem unitary_blocks (h : URelevant cv xs z)
    (x : Marked (badRankA xs (unitaryLabel cv))) (y : Marked (goodRankA xs (unitaryLabel cv)))
    (ob : S (badRankA xs (unitaryLabel cv))) (og : S (goodRankA xs (unitaryLabel cv)))
    (Cb : Fin (badRankA xs (unitaryLabel cv)) → Fin (badRankA xs (unitaryLabel cv)) → Prop)
    (Cg : Fin (goodRankA xs (unitaryLabel cv)) → Fin (goodRankA xs (unitaryLabel cv)) → Prop)
    (wb : Fin (badRankA xs (unitaryLabel cv)) → ℤ) (wg : Fin (goodRankA xs (unitaryLabel cv)) → ℤ)
    (hb : Coset (goodBit xs.sum (unitaryLabel cv)) wb)
    (hg : Coset (1 - goodBit xs.sum (unitaryLabel cv)) wg) :
    (x.circleTest true (x.shifted true (badTag cv xs).1 ob Cb wb) ↔ x.perfect) ∧
    y.circleTest true (y.shifted true (goodTag cv xs z).1 og Cg wg) := by
  rw [unitary_test _ _ _ _ _ hb, unitary_test _ _ _ _ _ hg, bad_tag_bit, good_tag_bit h]
  have hn : 1 - goodBit xs.sum (unitaryLabel cv) ≠ goodBit xs.sum (unitaryLabel cv) := by
    have := bit_lt xs.sum (unitaryLabel cv)
    omega
  simp [hn]

end BMSZ.Counting.Symmetric.Marked
