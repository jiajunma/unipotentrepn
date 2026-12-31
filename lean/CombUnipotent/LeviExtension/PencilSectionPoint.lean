import CombUnipotent.LeviExtension.MatrixParameterEntry
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Evaluate each option parameter in its two constructor cases -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (a : B) (t : σ) (F : E → U)

/-- Evaluate each option parameter in its two constructor cases. -/
theorem pencil_section_point (y : E) (z : B →ₐ[ℂ] ℂ) (hztime : z a = e y t)
    (hztensor : z.toLinearMap.rTensor U D = (1 : ℂ) ⊗ₜ[ℂ] F y) :
    ∀ i : Option ι, z (i.elim a (fun j ↦ read (v.coord j) D)) =
      i.elim (e y t) (fun j ↦ v.coord j (F y)) := by
  intro i
  cases i with
  | none =>
      simpa using hztime
  | some j =>
      simpa using matrix_parameter_entry D F z y hztensor (v.coord j)

end BMSZ.Theory.LeviExtension.Effective
