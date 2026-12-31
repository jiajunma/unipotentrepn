import CombUnipotent.LeviExtension.PencilSectionTime
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # The pencil assertion holds on both Option branches -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    {ι : Type} [Fintype ι] (v : Basis ι ℂ U)
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (a : B) (t : σ) (F : E → U)

/-- The pencil assertion holds on both Option branches. -/
theorem pencil_section_value
    (hv : ∀ l : Dual ℂ U, rational_value e x (fun y ↦ l (F y)) (read l X)) :
    ∀ i : Option ι, rational_value e x (fun y ↦ i.elim (e y t) (fun j ↦ v.coord j (F y))) (i.elim (x t) (fun j ↦ read (v.coord j) X)) := by
  intro i
  cases i with
  | none =>
      exact pencil_section_time e x t
  | some j =>
      exact hv (v.coord j)

end BMSZ.Theory.LeviExtension.Effective
