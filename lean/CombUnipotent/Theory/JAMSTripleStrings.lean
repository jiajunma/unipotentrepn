import CombUnipotent.Theory.JAMSNeutralStringLists

/-! # Half of the actual neutral operator in the two string conventions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit DualPart
open BMSZ.Theory BMSZ.Counting.DualGroup

theorem linear_string_spectrum (xs : DualPart) :
    (linearValues xs).Perm (xs.flatMap Neutral.spectrum) := by
  apply Multiset.coe_eq_coe.mp
  rw [linearValues_blocks, spectrum_multiset_sum]
  rw [show UnitaryLift.row = (fun m ↦ (↑(Neutral.spectrum m) : Multiset ℤ)) from funext neutral_row_list]

theorem triple_half_coordinates {n : ℕ} {f : BMSZ.Counting.Roots.Family} {V : Type} [AddCommGroup
    V] [Module ℂ V] [FiniteDimensional ℂ V] {D : BMSZ.Counting.DualGroup.Model n f V} {xs :
    DualPart} (A : BMSZ.Counting.DualGroup.Triple D) (h : Rows A.E xs) :
    ∃ e : V ≃ₗ[ℂ] BMSZ.Counting.Neutral.Strings xs, ∀ (v : V) (j : Fin xs.length) (i : Fin
      (xs.get j)), e ((2 : ℂ)⁻¹ • (A.H.val v)) j i = (2 : ℂ)⁻¹ • (((Neutral.spectrum (xs.get
      j)).getD i.val 0 : ℂ) • e v j i) := by
  obtain ⟨e, hmid, he⟩ := BMSZ.Counting.Neutral.compare_strings (BMSZ.Counting.DualGroup.operators A) h.sorted h.columns
  refine ⟨e, ?_⟩
  intro v j i
  rw [map_smul]
  change (2 : ℂ)⁻¹ • e ((BMSZ.Counting.DualGroup.operators A).H v) j i =
    (2 : ℂ)⁻¹ • (((Neutral.spectrum (xs.get j)).getD i.val 0 : ℂ) • e v j i)
  rw [← he v, neutral_row_term (xs.get j) i]
  exact congrArg (fun z : ℂ ↦ (2 : ℂ)⁻¹ • z)
    (BMSZ.Counting.Neutral.row_weight (xs.get j) (e v j) i)

theorem paired_string_spectrum (xs : DualPart) :
    (xs.flatMap Neutral.spectrum).Perm ((Neutral.values xs).flatMap (fun a ↦ [a, -a]) ++
      List.replicate (xs.sum % 2) 0) := by
  unfold Neutral.values
  rw [List.flatMap_map]
  exact Neutral.half_neutral xs

end BMSZ.Theory.Paper.JAMS.Family
