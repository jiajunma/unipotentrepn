import CombUnipotent.Symmetric.MarkedCompactRank
import CombUnipotent.Analysis.PositivePeterSeparation

/-! # Detection of nonzero compact convolutions by scalar tests -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen.Moment
open MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
  (i : K →* G) (X : Action G)
variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [PolynormableSpace ℂ X.V]

/-- Continuous kernels with finite translation span detect every nonzero vector.
Only scalar integrals are required. -/
theorem detected_coefficient (hc : ∀ x, Continuous fun k ↦ X.act (i k)⁻¹ x)
    {x : X.V} (hx : x ≠ 0) :
    ∃ κ : K → ℂ, Continuous κ ∧ FiniteKernel κ ∧
      ∃ L : X.V →L[ℂ] ℂ, (∫ k, κ k * L (X.act (i k)⁻¹ x) ∂dk) ≠ 0 := by
  by_contra hn
  have := separating (X := X.V)
  apply hx
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  have hm (κ : K → ℂ) (hk : Continuous κ) (hf : FiniteKernel κ) :
      (∫ k, κ k * L (X.act (i k)⁻¹ x) ∂dk) = 0 :=
    Classical.byContradiction fun he ↦ hn ⟨κ, hk, hf, L, he⟩
  have ht := OpenCell.Kernels.detect (OpenCell.Kernels.separates_compact K)
    (L.continuous.comp (hc x)) hm 1
  simp only [Function.comp_apply, map_one, inv_one, Module.End.one_apply] at ht
  exact ht

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
