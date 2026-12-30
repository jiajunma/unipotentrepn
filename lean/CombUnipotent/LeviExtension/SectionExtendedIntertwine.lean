import CombUnipotent.LeviExtension.StableResidualRegular

/-! # The base-changed intertwining identity follows by tensor induction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- The base-changed intertwining identity follows by tensor induction. -/
theorem section_extended_intertwine (e : M →ₗ[ℂ] F) (R : End ℂ M) (L : End ℂ F) (h : ∀ x : M, e (R x) = L (e x)) : ∀ u : Ω ⊗[ℂ] M, e.baseChange Ω (R.baseChange Ω u) = L.baseChange Ω (e.baseChange Ω u) := by
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
      simp only [map_add, hu, hv]
  | tmul z x =>
      simp [h x]

end BMSZ.Theory.LeviExtension.Effective
