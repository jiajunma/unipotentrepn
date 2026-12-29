import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Theory.JAMSAdjointModel

/-! # Hermitian adjoints of tensor products and fixed vectors modulo a subspace -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped TensorProduct InnerProductSpace

theorem full_tensor_adjoint {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (A B : Module.End ℂ V) (C D : Module.End ℂ W) (h
    : ∀ x y, inner ℂ (A x) y = inner ℂ x (B y)) (k : ∀ x y, inner ℂ (C x) y = inner ℂ x (D y)) (x y
    : V ⊗[ℂ] W) :
    inner ℂ (TensorProduct.map A C x) y = inner ℂ x (TensorProduct.map B D y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v' w' =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.inner_tmul, TensorProduct.inner_tmul, h, k]
    | add x y hx hy =>
      rw [map_add, inner_add_right, inner_add_right, hx, hy]
  | add x y hx hy =>
    rw [map_add, inner_add_left, inner_add_left, hx, hy]

theorem full_tensor_equivariant {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {W :
    Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {U : Type} [Ring U] [Algebra ℂ U] (P : V
    →ₗ[ℂ] U) (Q : W →ₗ[ℂ] U) (A : Module.End ℂ V) (B : Module.End ℂ W) (a : U ≃ₐ[ℂ] U) (h : ∀ v, P
    (A v) = a (P v)) (k : ∀ w, Q (B w) = a (Q w)) (m : V ⊗[ℂ] W →ₗ[ℂ] U) (hm : ∀ v w, m (v ⊗ₜ[ℂ] w)
    = P v * Q w) (x : V ⊗[ℂ] W) :
    m (TensorProduct.map A B x) = a (m x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul v w => rw [TensorProduct.map_tmul, hm, hm, h, k, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem fixed_modulo_orthogonal {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (K :
    Submodule ℂ V) (A B : Module.End ℂ V) (h : ∀ x y, inner ℂ (A x) y = inner ℂ x (B y)) (hb : ∀ x
    ∈ K, B x ∈ K) (v : V) (hv : v ∈ Kᗮ) (ha : A v - v ∈ K) :
    A v = v := by
  apply sub_eq_zero.mp
  refine orthogonal_fixed K (A - (1 : Module.End ℂ V)) (B - (1 : Module.End ℂ V)) ?_ ?_ v hv ha
  · intro x y
    change inner ℂ (A x - x) y = inner ℂ x (B y - y)
    rw [inner_sub_left, inner_sub_right, h x y]
  · intro x hx
    exact K.sub_mem (hb x hx) hx

end BMSZ.Theory.Paper.JAMS.Family
