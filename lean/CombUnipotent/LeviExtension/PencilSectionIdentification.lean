import CombUnipotent.LeviExtension.MatrixParameterIdentification
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Identify both readings from the pointwise section equations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (a : B) (t : σ) (F : E → U)

/-- Identify both readings from the pointwise section equations. -/
theorem pencil_section_identification (w : B →ₐ[ℂ] Ω)
    (h : ∀ i : Option ι,
      w (i.elim a (fun j ↦ read (v.coord j) D)) =
        i.elim (x t) (fun j ↦ read (v.coord j) X)) :
    w a = x t ∧ w.toLinearMap.rTensor U D = X := by
  have htime : w a = x t := by
    simpa using h none
  have hcoord : ∀ i : ι, w (read (v.coord i) D) = read (v.coord i) X := by
    intro i
    simpa using h (some i)
  have htensor : w.toLinearMap.rTensor U D = X :=
    matrix_parameter_identification v X D w hcoord
  exact ⟨htime, htensor⟩

end BMSZ.Theory.LeviExtension.Effective
