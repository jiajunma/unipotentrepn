import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Pointwise fibre dimensions agree -/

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

/-- Pointwise fibre dimensions agree. -/
theorem signed_fibre_rank (w : ∀ i : Λ, Fibre N (e i) ≃ₗ[ℂ] Fibre N x) :
    ∀ i : Λ, finrank ℂ (Fibre N (e i)) = finrank ℂ (Fibre N x) := by
  intro i
  exact (w i).finrank_eq

end BMSZ.Theory.LeviExtension.Effective
