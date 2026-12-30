import CombUnipotent.AC.TensorFold

/-! # Inverse formulas and right Weyl linearity -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra
open scoped Classical TensorProduct
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {W : Type} [Ring W] [Algebra ℂ W]
  {L : Type} [LieRing L] [LieAlgebra ℂ L] {B : Type} [Ring B] [Algebra ℂ B]
  (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] W)
  (π : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] B)
  (J : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ L))
  (ker : ∀ u, u ∈ J ↔ π u = 0) (onto : Function.Surjective π)

include ker onto in
theorem insert_eliminate (x : TensorSpace ρ π) :
    insertUnit ρ π J ker (eliminate ρ π J ker onto x) = x := by
  obtain ⟨w,rfl⟩ := project_onto (diagonalIdeal ρ π) x
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul w b =>
    obtain ⟨u,rfl⟩ := onto b
    rw [← tensorClass_apply,eliminate_pure,tensor_reduce]

include ker onto in
theorem eliminate_insert (y : RightSpace (incoming ρ J)) :
    eliminate ρ π J ker onto (insertUnit ρ π J ker y) = y := by
  obtain ⟨w,rfl⟩ := project_onto (incoming ρ J) y
  rw [insert_apply,← map_one π,eliminate_pure,antipode_one,map_one,one_mul]

def tensor_equiv (ker : ∀ u, u ∈ J ↔ π u = 0) (onto : Function.Surjective π) :
    TensorSpace ρ π ≃ₗ[ℂ] RightSpace (incoming ρ J) :=
  { eliminate ρ π J ker onto with
    invFun := insertUnit ρ π J ker
    left_inv := insert_eliminate ρ π J ker onto
    right_inv := eliminate_insert ρ π J ker onto }

theorem tensor_equiv_apply (w : W) (u : UniversalEnvelopingAlgebra ℂ L) :
    tensor_equiv ρ π J ker onto (tensorClass ρ π w (π u)) =
      project (incoming ρ J) (ρ (antipode L u)*w) :=
  eliminate_pure ρ π J ker onto w u

theorem insert_right (w : W) (y : RightSpace (incoming ρ J)) :
    insertUnit ρ π J ker (rightOp (incoming ρ J) w y) =
      rightOp (diagonalIdeal ρ π) (w ⊗ₜ[ℂ] (1 : B)) (insertUnit ρ π J ker y) := by
  obtain ⟨v,rfl⟩ := project_onto (incoming ρ J) y
  rw [rightOp_project,insert_apply,insert_apply,tensorClass_apply,tensorClass_apply,
    rightOp_project,Algebra.TensorProduct.tmul_mul_tmul,one_mul]

theorem tensor_right (w : W) (x : TensorSpace ρ π) :
    tensor_equiv ρ π J ker onto (rightOp (diagonalIdeal ρ π) (w ⊗ₜ[ℂ] (1 : B)) x) =
      rightOp (incoming ρ J) w (tensor_equiv ρ π J ker onto x) := by
  apply (tensor_equiv ρ π J ker onto).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = insertUnit ρ π J ker (rightOp _ _ (eliminate ρ π J ker onto x))
  rw [insert_right,insert_eliminate]

end BMSZ.AC.IdealTransfer
