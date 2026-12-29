import CombUnipotent.Annihilator.FaithfulGenerator
import CombUnipotent.Annihilator.Adjoint
import CombUnipotent.Annihilator.Growth
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Coproduct and convolution on words with shifted generators -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.LieData
open Module LieAlgebra LieModule
open scoped Classical

variable (D : LieData)
open scoped TensorProduct

attribute [local instance 2000] LieRing.ofAssociativeRing

/-- The primitive coproduct on the enveloping algebra. -/
def primitive : D.U →ₐ[ℂ] D.U ⊗[ℂ] D.U :=
  let i : D.U →ₐ[ℂ] D.U ⊗[ℂ] D.U := Algebra.TensorProduct.includeLeft
  let j : D.U →ₐ[ℂ] D.U ⊗[ℂ] D.U := Algebra.TensorProduct.includeRight
  UniversalEnvelopingAlgebra.lift ℂ {
    toLinearMap := (i.toLinearMap.comp D.gen) + (j.toLinearMap.comp D.gen)
    map_lie' := fun {x y} ↦ by
      change D.gen (ad ℂ D.L x y) ⊗ₜ[ℂ] (1 : D.U) +
        (1 : D.U) ⊗ₜ[ℂ] D.gen (ad ℂ D.L x y) =
        ⁅D.gen x ⊗ₜ[ℂ] (1 : D.U) + (1 : D.U) ⊗ₜ[ℂ] D.gen x,
         D.gen y ⊗ₜ[ℂ] (1 : D.U) + (1 : D.U) ⊗ₜ[ℂ] D.gen y⁆
      simp only [D.bracket_gen,Ring.lie_def,TensorProduct.tmul_sub,TensorProduct.sub_tmul,
        add_mul,mul_add,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      abel }

theorem primitive_gen (x : D.L) :
    D.primitive (D.gen x) = D.gen x ⊗ₜ[ℂ] (1 : D.U) + (1 : D.U) ⊗ₜ[ℂ] D.gen x := by
  unfold primitive gen
  exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x

def letter (x : D.L) (a : ℂ) : D.U := D.gen x - algebraMap ℂ D.U a

theorem primitive_letter (x : D.L) (a : ℂ) :
    D.primitive (D.letter x a) = D.gen x ⊗ₜ[ℂ] (1 : D.U) +
      (1 : D.U) ⊗ₜ[ℂ] D.letter x a := by
  rw [letter,map_sub,D.primitive_gen,D.primitive.commutes,Algebra.TensorProduct.algebraMap_apply',
    TensorProduct.tmul_sub,add_sub_assoc]

def onTensors (f g : Dual ℂ D.U) : Dual ℂ (D.U ⊗[ℂ] D.U) :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map f g)

theorem onTensors_pure (f g : Dual ℂ D.U) (u v : D.U) :
    D.onTensors f g (u ⊗ₜ[ℂ] v) = f u * g v := by
  simp [onTensors]

def convolve (f g : Dual ℂ D.U) := (D.onTensors f g).comp D.primitive.toLinearMap

def prefixDual (f : Dual ℂ D.U) (u : D.U) : Dual ℂ D.U :=
  f.comp (LinearMap.mul ℂ D.U u)

theorem convolve_one (f g : Dual ℂ D.U) :
    D.convolve f g 1 = f 1 * g 1 := by
  change D.onTensors f g (D.primitive 1) = _
  rw [map_one,Algebra.TensorProduct.one_def,D.onTensors_pure]

theorem paired_mul (f g : Dual ℂ D.U) (u v : D.U) (z : D.U ⊗[ℂ] D.U) :
    D.onTensors f g ((u ⊗ₜ[ℂ] v) * z) =
      D.onTensors (D.prefixDual f u) (D.prefixDual g v) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [mul_zero,map_zero,map_zero]
  | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul,D.onTensors_pure,D.onTensors_pure]; rfl
  | add x y i j => rw [mul_add,map_add,i,j,map_add]

theorem convolve_step (f g : Dual ℂ D.U) (x : D.L) (a : ℂ) (u : D.U) :
    D.convolve f g (D.letter x a * u) =
      D.convolve (D.prefixDual f (D.gen x)) g u +
      D.convolve f (D.prefixDual g (D.letter x a)) u := by
  have h (k : Dual ℂ D.U) : D.prefixDual k 1 = k := by
    ext v
    change k (1 * v) = _
    rw [one_mul]
  change D.onTensors f g (D.primitive _) = _
  rw [map_mul,D.primitive_letter,add_mul,map_add,D.paired_mul,D.paired_mul,h,h]
  rfl

end BMSZ.Counting.Continuation.AV.LieData
