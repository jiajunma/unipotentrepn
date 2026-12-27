import CombUnipotent.Analysis.CompactVacuumComponent
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The determinant of a reflection in a real unit vector -/

noncomputable section

namespace BMSZ.ClassicalSpace
open scoped Classical ComplexConjugate Real

open Analysis.Symplectic.Two Analysis.Symplectic.Two.Inactive
open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (C : ClassicalSpace V)

/-- A rank-one determinant identity independent of the choice of coordinates. -/
theorem det_line (f : V →ₗ[ℂ] ℂ) (x : V) :
    LinearMap.det (1 + f.smulRight x) = 1 + f x := by
  let b := Module.finBasis ℂ V
  let u := fun i ↦ b.repr x i
  let v := fun i ↦ f (b i)
  have he : LinearMap.toMatrix b b (f.smulRight x) =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [LinearMap.toMatrix_apply,Matrix.mul_apply,u,v,mul_comm]
  rw [← LinearMap.det_toMatrix b,map_add,he,LinearMap.toMatrix_one,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hf := congrArg f (b.sum_repr x)
  rw [map_sum] at hf
  exact congrArg (1 + ·) (by simpa [u,v,dotProduct,mul_comm] using hf)

theorem det_phase {x : V} (hx : C.h x x = 1) (z : ℂ) :
    LinearMap.det (phaseLine C x z) = z := by
  let f : V →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ (z-1) * C.h v x
      map_add' := by intros; simp [ClassicalSpace.h,mul_add]
      map_smul' := by intros; simp [ClassicalSpace.h,mul_left_comm] }
  have he : phaseLine C x z = 1 + f.smulRight x :=
    LinearMap.ext fun v ↦ phaseLine_apply C x z v
  rw [he,det_line]
  change 1 + ((z-1) * C.h x x) = z
  rw [hx,mul_one,add_sub_cancel]

end BMSZ.ClassicalSpace
