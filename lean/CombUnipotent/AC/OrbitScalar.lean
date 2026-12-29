import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A nonzero scalar gives an automorphism over the operator ring
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k Y : Type} [Field k] [AddCommGroup Y] [Module k Y]

theorem scalar_lift {R : Type} [Ring R] [Module R Y] [SMulCommClass k R Y] (c : k) (hc : c ≠ 0) :
  ∃ a : Y ≃ₗ[R] Y, ∀ y, a y = c • y := by
  let a : Y ≃ₗ[R] Y :=
    { toFun := fun y => c • y
      invFun := fun y => c⁻¹ • y
      left_inv := by
        intro y
        simp only [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := by
        intro y
        simp only [smul_smul, mul_inv_cancel₀ hc, one_smul]
      map_add' := by
        intro x y
        exact smul_add c x y
      map_smul' := by
        intro r y
        exact smul_comm c r y }
  exact ⟨a, fun y => rfl⟩

end BMSZ.AC.Orbit
