import CombUnipotent.LeviExtension.MatrixParameterSeparation
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Coordinate matching identifies the induced tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (F : E → U)

/-- Coordinate matching identifies the induced tensor. -/
theorem matrix_parameter_identification (w : B →ₐ[ℂ] Ω) (hw : ∀ i, w (read (v.coord i) D) = read (v.coord i) X) : w.toLinearMap.rTensor U D = X := by
  apply matrix_parameter_separation (v := v)
  intro i
  rw [corrected_path_entry w D (v.coord i) (read (v.coord i) D) rfl]
  exact hw i

end BMSZ.Theory.LeviExtension.Effective
