import CombUnipotent.Classical.Trace
import Mathlib.LinearAlgebra.Pi

/-! # Averaging a retraction between two spaces with involution -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Symmetrizing a left inverse preserves the retraction property. -/
theorem equivariant_retraction (F : Module.End ℂ V) (G : Module.End ℂ W) (i : W →ₗ[ℂ] V)
    (p : V →ₗ[ℂ] W) (hf : Function.Involutive F) (hg : Function.Involutive G)
    (hi : ∀ w, F (i w) = i (G w)) (hp : ∀ w, p (i w) = w) :
  ∃ q : V →ₗ[ℂ] W, (∀ w, q (i w) = w) ∧ ∀ v, q (F v) = G (q v) := by
  let q : V →ₗ[ℂ] W := (2 : ℂ)⁻¹ • (p + G ∘ₗ (p ∘ₗ F))
  have hq (v : V) : q v = (2 : ℂ)⁻¹ • (p v + G (p (F v))) := rfl
  refine ⟨q, ?_, ?_⟩
  · intro w
    rw [hq, hp w, hi w, hp (G w), hg w, ← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · intro v
    rw [hq, hq, hf v, map_smul, map_add, hg (p (F v)), add_comm (p (F v))]

end BMSZ.Orbit.Eigenflag
