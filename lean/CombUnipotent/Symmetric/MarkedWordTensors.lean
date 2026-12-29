import CombUnipotent.Symmetric.MarkedMonomialLie
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Matrix coefficients and eigenvalues of tensor words -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Symmetric.Marked BMSZ.Counting.Symmetric.Marked.Cartan
open BMSZ.Counting.Symmetric.Marked.Frame
open scoped TensorProduct

theorem monomial_zero {n : ℕ} (z : Fin n → ℂˣ) :
    monomial 0 z = 1 := by
  change (Finset.prod Finset.univ (fun i : Fin n => (z i : ℂ) ^ ((0 : Fin n → ℤ) i))) = 1
  simp

theorem dual_diagonal {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V)
    (π : Representation ℂ (V ≃ₗ[ℂ] V) V) (hπ : ∀ (g : V ≃ₗ[ℂ] V) v, π g v = g v) (i : Fin n)
    (z : Fin n → ℂˣ) :
    π.dual (diag B z) (B.dualBasis i) = (z i : ℂ)⁻¹ • B.dualBasis i := by
  apply B.ext
  intro j
  change B.dualBasis i (π ((diag B z)⁻¹) (B j)) =
    (z i : ℂ)⁻¹ * B.dualBasis i (B j)
  rw [hπ, ← map_inv, diag_apply, map_smul]
  by_cases h : j = i
  · subst j
    simp [B.dualBasis_apply_self, smul_eq_mul, Units.val_inv_eq_inv_val]
  · simp [B.dualBasis_apply_self, h]

theorem dual_coefficient {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : Representation ℂ (V ≃ₗ[ℂ] V) V) (hπ : ∀ (g : V ≃ₗ[ℂ] V) v, π g v = g v) (v : Dual ℂ V)
    (L : Dual ℂ (Dual ℂ V)) :
    ∃ x : V, (fun g ↦ L (π.dual g v)) = fun g ↦ v (g⁻¹ x) := by
  let x : V := (Module.evalEquiv ℂ V).symm L
  refine ⟨x, ?_⟩
  funext g
  rw [← Module.apply_evalEquiv_symm_apply ℂ V (π.dual g v) L]
  change v (π g⁻¹ x) = v (g⁻¹ x)
  rw [hπ]

theorem tensor_eigen {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {G : Type} [Group G] (ρ : Representation ℂ G U) (σ : Representation ℂ G W) (g : G) (x : U)
    (y : W) (a b : ℂ) (hx : ρ g x = a • x) (hy : σ g y = b • y) :
    (ρ.tprod σ) g (x ⊗ₜ[ℂ] y) = (a * b) • (x ⊗ₜ[ℂ] y) := by
  rw [Representation.tprod_apply, TensorProduct.map_tmul, hx, hy,
    TensorProduct.smul_tmul_smul]

theorem tensor_coefficient_sum {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] {I : Type} [Fintype I] (b : Basis I ℂ U) (x : U) (y : W) (L : Dual ℂ (U ⊗[ℂ] W)) :
    L (x ⊗ₜ[ℂ] y) = ∑ i, b.repr x i * L (b i ⊗ₜ[ℂ] y) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]

theorem products_sum_mem {I G : Type} [Fintype I] (A : Subalgebra ℂ (G → ℂ)) (f h : I → G → ℂ)
    (hf : ∀ i, f i ∈ A) (hh : ∀ i, h i ∈ A) :
    (fun g ↦ ∑ i, f i g * h i g) ∈ A := by
  have h_eq : (fun g ↦ ∑ i, f i g * h i g) = ∑ i, f i * h i := by
    funext g
    simp [Finset.sum_apply, Pi.mul_apply]
  rw [h_eq]
  exact A.sum_mem fun i _ ↦ A.mul_mem (hf i) (hh i)

theorem trivial_coefficient {G : Type} [Group G] (A : Subalgebra ℂ (G → ℂ)) (x : ℂ)
    (L : Dual ℂ ℂ) :
    (fun g ↦ L (Representation.trivial ℂ G ℂ g x)) ∈ A := by exact A.algebraMap_mem (L x)

theorem signed_additive_induction (P : ℤ → Prop) (hz : P 0) (hp : P 1) (hn : P (-1))
    (hs : ∀ a b, P a → P b → P (a + b)) (k : ℤ) :
    P k := by
  have h : ∀ n : ℕ, P (n : ℤ) ∧ P (-(n : ℤ)) := by
    intro n
    induction n with
    | zero =>
        constructor
        · simpa using hz
        · simpa using hz
    | succ n ih =>
        constructor
        · simpa only [Nat.cast_succ] using hs (n : ℤ) 1 ih.1 hp
        · have h' := hs (-(n : ℤ)) (-1) ih.2 hn
          have e : -(↑(n + 1) : ℤ) = -(n : ℤ) + (-1 : ℤ) := by
            rw [Nat.cast_succ]
            ring
          rw [← e] at h'
          exact h'
  cases k with
  | ofNat n => exact (h n).1
  | negSucc n => exact (h (n + 1)).2

theorem integral_grid_induction {n : ℕ} (P : (Fin n → ℤ) → Prop) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u + v)) (he : ∀ i k, P (Pi.single i k)) (w : Fin n → ℤ) :
    P w := by
  have h : ∀ s : Finset (Fin n), P (∑ i ∈ s, Pi.single i (w i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | insert a s hna ih =>
        rw [Finset.sum_insert hna]
        exact ha _ _ (he a (w a)) ih
  have hu := h Finset.univ
  rw [Finset.univ_sum_single w] at hu
  exact hu

theorem tensor_basis_vector {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] {I J : Type} (b : Basis I ℂ U) (c : Basis J ℂ W) (i : I) (j : J) :
    (b.tensorProduct c) (i, j) = b i ⊗ₜ[ℂ] c j ∧ (b.tensorProduct c) (i, j) ≠ 0 := by
  exact ⟨Module.Basis.tensorProduct_apply b c i j, (b.tensorProduct c).ne_zero (i, j)⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
