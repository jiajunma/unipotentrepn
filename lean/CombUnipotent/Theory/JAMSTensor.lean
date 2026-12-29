import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # The adjoint of a tensor derivation and the multiplication map -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped TensorProduct InnerProductSpace

theorem adjoint_pair_tensor {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (A B : Module.End ℂ V)
    (C D : Module.End ℂ W) (h : ∀ v w, inner ℂ (A v) w = inner ℂ v (B w))
    (k : ∀ v w, inner ℂ (C v) w = inner ℂ v (D w)) (x y : V ⊗[ℂ] W) :
    inner ℂ ((A.rTensor W + C.lTensor V) x) y = inner ℂ x ((B.rTensor W + D.lTensor V) y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v' w' =>
      simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        inner_add_left, inner_add_right, TensorProduct.inner_tmul, h, k]
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, inner_add_right, ih₁, ih₂, inner_add_right]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, inner_add_left, ih₁, ih₂, inner_add_left]

theorem product_map_commutator {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {U : Type} [Ring U] [Algebra ℂ U]
    (P : V →ₗ[ℂ] U) (Q : W →ₗ[ℂ] U) (A : Module.End ℂ V) (C : Module.End ℂ W) (a : U)
    (h : ∀ v, P (A v) = a * P v - P v * a) (k : ∀ w, Q (C w) = a * Q w - Q w * a)
    (m : V ⊗[ℂ] W →ₗ[ℂ] U) (hm : ∀ v w, m (v ⊗ₜ[ℂ] w) = P v * Q w) (x : V ⊗[ℂ] W) :
    m ((A.rTensor W + C.lTensor V) x) = a * m x - m x * a := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
      simp only [LinearMap.add_apply, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, map_add, hm, h, k]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
  | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add]
      simp only [mul_add, add_mul]
      abel

end BMSZ.Theory.Paper.JAMS.AdjointSpace
