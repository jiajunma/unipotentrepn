import CombUnipotent.LeviExtension.SignedFibreSum
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Constant families give the cardinality multiple of the fibre dimension -/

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

/-- Constant families give the cardinality multiple of the fibre dimension. -/
theorem signed_fibre_source (x : Module.End ℂ X) :
    (∑ _i : Λ, finrank ℂ (Fibre N x)) =
      Fintype.card Λ * finrank ℂ (Fibre N x) := by
  simpa using (signed_fibre_sum (N := N) (e := fun _ : Λ => x) (x := x)
    (fun _ => LinearEquiv.refl ℂ (Fibre N x)))

end BMSZ.Theory.LeviExtension.Effective
