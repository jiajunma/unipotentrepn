import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Specialize the rational-value hypothesis at each coordinate functional -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (F : E → U)

/-- Specialize the rational-value hypothesis at each coordinate functional. -/
theorem matrix_parameter_value (h : ∀ l : Dual ℂ U, rational_value e x (fun y ↦ l (F y)) (read l X)) : ∀ i, rational_value e x (fun y ↦ v.coord i (F y)) (read (v.coord i) X) := by
  intro i
  exact h (v.coord i)

end BMSZ.Theory.LeviExtension.Effective
