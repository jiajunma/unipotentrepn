import CombUnipotent.LeviExtension.TensorFunctions

/-! # Every regular vector function comes from a tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Every regular vector function comes from a tensor. -/
theorem tensor_regular_lift {y : G → U} (hy : y ∈ regular A U) :
    ∃ t : A ⊗[ℂ] U, tensorFunctions A U t = y := by
  suffices h : ∀ a : A, ∃ t : A ⊗[ℂ] U, tensorFunctions A U t = a • y by
    obtain ⟨t, ht⟩ := h 1
    refine ⟨t, ?_⟩
    simpa using ht
  induction hy using Submodule.span_induction with
  | mem x hx =>
      intro a
      rcases hx with ⟨u, rfl⟩
      refine ⟨a ⊗ₜ[ℂ] u, ?_⟩
      funext g
      rfl
  | zero =>
      intro a
      exact ⟨0, by simp⟩
  | add x y hx hy px py =>
      intro a
      obtain ⟨tx, htx⟩ := px a
      obtain ⟨ty, hty⟩ := py a
      refine ⟨tx + ty, ?_⟩
      rw [map_add, htx, hty, smul_add]
  | smul a x hx px =>
      intro b
      obtain ⟨t, ht⟩ := px (b * a)
      refine ⟨t, ?_⟩
      rw [ht, mul_smul]

end BMSZ.Theory.LeviExtension.CompactBase
