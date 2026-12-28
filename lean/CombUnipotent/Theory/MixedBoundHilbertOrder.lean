import CombUnipotent.Theory.MixedBoundHilbertDimension

/-! # The cumulative Hilbert function computes quotient growth -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) (n : ℕ)


def hilbert := ∑ j ∈ Finset.range (n+1), finrank ℂ (principal_space B I j)

theorem hilbert_eq : hilbert B I n = size I B.V n := by
  induction n with
  | zero =>
    have h : preceding B I 0 = ⊥ := by rw [preceding,Layers.start,Submodule.map_bot]
    have e := symbol_dimension B I 0
    rw [h,finrank_bot,add_zero] at e
    simpa [hilbert] using e
  | succ n ih =>
    have h : preceding B I (n+1) = image I B.V n := rfl
    have e := symbol_dimension B I (n+1)
    rw [h,add_comm] at e
    rw [hilbert,Finset.sum_range_succ,← e]
    exact congrArg (· + _) ih

theorem hilbert_growth (d : ℕ) :
    Growth I d ↔ ∃ C : ℕ, ∀ k, hilbert B I k ≤ C * (k+1)^d := by
  simp only [growth_iff B,hilbert_eq]

theorem principal_finite : Module.Finite ℂ (principal_space B I n) := by
  have := Module.Finite.of_fg (B.fg.pow n)
  exact Module.Finite.range _

end BMSZ.Theory.MixedBound
