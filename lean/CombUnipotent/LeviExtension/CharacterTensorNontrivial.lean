import Mathlib.RingTheory.TensorProduct.Basic
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Base change gives a functional nonzero at 1 ⊗ₜ 1 -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]

/-- Base change gives a functional nonzero at 1 ⊗ₜ 1. -/
theorem character_tensor_nontrivial [Algebra A B] [Algebra A Ω] (r : B →ₗ[A] Ω) (hr : r 1 = 1) : Nontrivial (Ω ⊗[A] B) := by
  let L : Ω ⊗[A] B →ₗ[Ω] Ω := LinearMap.liftBaseChange Ω r
  let x : Ω ⊗[A] B := (1 : Ω) ⊗ₜ[A] (1 : B)
  have hx : L x = 1 := by
    simp [L, x, hr]
  refine ⟨⟨x, 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun y => L y) h
  rw [hx, map_zero] at h0
  exact one_ne_zero h0

end BMSZ.Theory.LeviExtension.Effective
