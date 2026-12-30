import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # A pointwise subsingleton fibre makes the fibre-dimension sum zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ.Analysis.SectionTen.Moment

variable {X Λ : Type} [AddCommGroup X] [Module ℂ X]
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly X) N]
    [IsScalarTower ℂ (Poly X) N] [Fintype Λ]
    (e : Λ → Module.End ℂ X) (x : Module.End ℂ X)

/-- A pointwise subsingleton fibre makes the fibre-dimension sum zero. -/
theorem signed_fibre_zero (h : ∀ i, Subsingleton (Fibre N (e i))) :
    ∑ i : Λ, finrank ℂ (Fibre N (e i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  letI := h i
  apply Module.finrank_zero_of_subsingleton

end BMSZ.Theory.LeviExtension.Effective
