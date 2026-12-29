import CombUnipotent.AC.LocalDerivation
import CombUnipotent.AC.DualSmooth
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Dualize an invertible coordinate derivative matrix -/

noncomputable section

namespace BMSZ.AC.Submersion
open Algebra
open scoped Classical

variable {K R A B ι : Type} [Field K] [CommRing R] [CommRing A] [CommRing B]
  [Fintype ι] [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
  (y : ι → R) (D : ι → Derivation K A A)

def jacobian : Matrix ι ι A := Matrix.of fun i j ↦ D j (algebraMap R A (y i))

def dual (j : ι) : Derivation K A A := ∑ l, ((jacobian y D)⁻¹ l j) • D l

theorem dual_apply (h : IsUnit (jacobian y D).det) (i j : ι) :
    dual y D j (algebraMap R A (y i)) = if i = j then 1 else 0 := by
  let Z := jacobian y D
  let x := algebraMap R A (y i)
  change (↑(∑ l, (Z⁻¹ l j) • D l) : A →ₗ[K] A) x = _
  rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply]
  have hz := congrFun (congrFun (Z.mul_nonsing_inv h) i) j
  rw [Matrix.mul_apply,Matrix.one_apply] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro l _
  exact mul_comm _ _

theorem smooth_of_unit [Smooth K A] [IsNoetherianRing R]
    (hy : Algebra.adjoin K (Set.range y) = ⊤) (h : IsUnit (jacobian y D).det) :
    Smooth R A := smooth_of_dual y (dual y D) hy (dual_apply y D h)

variable [Algebra K B] [Algebra R B] [Algebra A B] [IsScalarTower K R B]
  [IsScalarTower R A B] [IsScalarTower K A B] [FormallyEtale A B]

theorem determinant_image :
    algebraMap A B (jacobian y D).det =
      (jacobian y (fun i ↦ push B (D i))).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change algebraMap A B (D j (algebraMap R A (y i))) = push B (D j) (algebraMap R B (y i))
  rw [IsScalarTower.algebraMap_apply R A B,push_apply]

end BMSZ.AC.Submersion
