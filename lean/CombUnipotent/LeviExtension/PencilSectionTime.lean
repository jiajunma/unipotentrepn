import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Specialize polynomial rational values to the time coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (a : B) (t : σ) (F : E → U)

/-- Specialize polynomial rational values to the time coordinate. -/
theorem pencil_section_time (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → Ω) (t : σ) : rational_value e x (fun y ↦ e y t) (x t) := by
  refine ⟨MvPolynomial.X t, (1 : MvPolynomial σ ℂ), ?_, ?_, ?_⟩
  · simp
  · apply near_zero.all
    intro y
    simp
  · simp

end BMSZ.Theory.LeviExtension.Effective
