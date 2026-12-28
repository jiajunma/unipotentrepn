import CombUnipotent.Theory.MixedBoundNormalGenerate

/-! # Exact agreement of polynomial growth with dimension by projections -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ}
  (b : Basis (Fin r) ℂ (Module.End ℂ B.V)) {d : ℕ}


theorem growth_by_projections :
    Growth I d ↔ ∀ a : Fin (d+1) → Coordinate B.V, ¬ Dominant B I a := by
  constructor
  · intro h a ha
    exact (Nat.not_succ_le_self d) (projection_degree B I a ha h)
  intro h
  have : FiniteDimensional ℂ B.V := Module.Finite.of_fg B.fg
  let c := Module.finBasis ℂ (Module.End ℂ B.V)
  exact constrained B I c (fun s ↦ h (c.coord ∘ s))

theorem growth_iff_dimension :
    Growth I d ↔ ∀ k : ℕ, ∀ a : Fin k → Coordinate B.V, Dominant B I a → k ≤ d := by
  constructor
  · exact fun h _ a ha ↦ projection_degree B I a ha h
  intro h
  exact (growth_by_projections B I).mpr fun a ha ↦ Nat.not_succ_le_self d (h _ a ha)

include B in
theorem finite_growth : ∃ n : ℕ, Growth I n := by
  have : FiniteDimensional ℂ B.V := Module.Finite.of_fg B.fg
  let c := Module.finBasis ℂ (Module.End ℂ B.V)
  refine ⟨finrank ℂ (Module.End ℂ B.V),constrained B I c ?_⟩
  intro s _
  have := Fintype.card_le_of_injective s s.injective
  simp only [Fintype.card_fin] at this
  omega

end BMSZ.Theory.MixedBound
