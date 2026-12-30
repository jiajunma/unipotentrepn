import CombUnipotent.AC.TransferRelations
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Right multiplication on the linear quotient by a right ideal -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra
open scoped Classical TensorProduct
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {W : Type} [Ring W] [Algebra ℂ W]

variable (H : Submodule Wᵐᵒᵖ W)

abbrev RightSpace := W ⧸ H.restrictScalars ℂ

abbrev project : W →ₗ[ℂ] RightSpace H := (H.restrictScalars ℂ).mkQ

theorem project_zero (w : W) : project H w = 0 ↔ w ∈ H :=
  Submodule.Quotient.mk_eq_zero _

theorem project_onto : Function.Surjective (project H) :=
  (H.restrictScalars ℂ).mkQ_surjective

def rightOp (w : W) : End ℂ (RightSpace H) :=
  (H.restrictScalars ℂ).mapQ (H.restrictScalars ℂ) (LinearMap.mulRight ℂ w)
    fun _ hx ↦ H.smul_mem (MulOpposite.op w) hx

theorem rightOp_project (w v : W) : rightOp H w (project H v) = project H (v*w) := rfl

theorem rightOp_one : rightOp H 1 = 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := project_onto H x
  rw [rightOp_project,mul_one,Module.End.one_apply]

theorem rightOp_mul (w v : W) :
    rightOp H (w*v) = rightOp H v * rightOp H w := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := project_onto H x
  rw [rightOp_project,Module.End.mul_apply,rightOp_project,rightOp_project,mul_assoc]

end BMSZ.AC.IdealTransfer
