import CombUnipotent.LeviExtension.PencilSectionPoint
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Extend the pointwise matrix-parameter section to all coordinates near zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (a : B) (t : σ) (F : E → U)

/-- Extend the pointwise matrix-parameter section to all coordinates near zero. -/
theorem pencil_section_open (H : near_zero e (fun y ↦ e y t ≠ 0 → ∃ z : B →ₐ[ℂ] ℂ, z a = e y t ∧ z.toLinearMap.rTensor U D = (1 : ℂ) ⊗ₜ[ℂ] F y)) :
    near_zero e (fun y ↦ e y t ≠ 0 → ∃ z : B →ₐ[ℂ] ℂ, ∀ i : Option ι, z (i.elim a (fun j ↦ read (v.coord j) D)) = i.elim (e y t) (fun j ↦ v.coord j (F y))) := by
  refine H.mono ?_
  intro y hy hne
  rcases hy hne with ⟨z, hza, hzD⟩
  exact ⟨z, pencil_section_point (e := e) (v := v) (D := D) (a := a) (t := t) (F := F) y z hza hzD⟩

end BMSZ.Theory.LeviExtension.Effective
