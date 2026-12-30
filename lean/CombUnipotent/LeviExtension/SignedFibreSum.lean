import CombUnipotent.LeviExtension.SignedFibreRank
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Each summand has the same dimension, so the sum is a constant multiple -/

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

/-- Each summand has the same dimension, so the sum is a constant multiple. -/
theorem signed_fibre_sum (w : ∀ i, Fibre N (e i) ≃ₗ[ℂ] Fibre N x) :
    ∑ i : Λ, finrank ℂ (Fibre N (e i)) = Fintype.card Λ * finrank ℂ (Fibre N x) := by
  calc
    ∑ i : Λ, finrank ℂ (Fibre N (e i)) =
        ∑ i : Λ, finrank ℂ (Fibre N x) := by
      exact Finset.sum_congr rfl (fun i _ => (w i).finrank_eq)
    _ = Fintype.card Λ * finrank ℂ (Fibre N x) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end BMSZ.Theory.LeviExtension.Effective
