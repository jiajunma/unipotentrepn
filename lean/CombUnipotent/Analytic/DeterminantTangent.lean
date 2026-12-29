import CombUnipotent.Analytic.UnitModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Tangent terms of the determinant at the identity -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem det_permutation_moved_except {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι} (hs
    : σ ≠ 1) (i : ι) :
    ∃ j : ι, j ≠ i ∧ σ j ≠ j := by
  by_contra h
  have hfix : ∀ j : ι, j ≠ i → σ j = j := by
    intro j hji
    by_contra hsj
    exact h ⟨j, hji, hsj⟩
  apply hs
  ext j
  change σ j = j
  by_cases hji : j = i
  · subst j
    by_contra hsi
    have h1 : σ (σ i) = σ i := hfix (σ i) hsi
    have h2 : σ i = i := σ.injective h1
    exact hsi h2
  · exact hfix j hji

theorem det_identity_cofactor {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (∏ j ∈ Finset.univ.erase i, (1 : Matrix ι ι ℂ) j j) = (1 : ℂ) := by simp

theorem det_permutation_cofactor_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι} {i
    j : ι} (hj : j ≠ i) (hm : σ j ≠ j) :
    (∏ k ∈ Finset.univ.erase i, (1 : Matrix ι ι ℂ) (σ k) k) = (0 : ℂ) := by
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (Matrix.one_apply_ne hm)

theorem det_path_perm_deriv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ) (X :
    Matrix ι ι ℂ) (z : ℂ) (σ : Equiv.Perm ι) (hd : ∀ i j, HasDerivAt (fun w ↦ A w i j) (X i j) z) :
    HasDerivAt (fun w ↦ ∏ i, A w (σ i) i) (∑ i, (∏ j ∈ Finset.univ.erase i, A z (σ j) j) • X (σ
      i) i) z := by
  exact HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i w ↦ A w (σ i) i) (f' := fun i ↦ X (σ i) i) (fun i _ ↦ hd (σ i) i)

theorem det_path_signed_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ) (d :
    Equiv.Perm ι → ℂ) (z : ℂ) (hd : ∀ σ, HasDerivAt (fun w ↦ ∏ i, A w (σ i) i) (d σ) z) :
    HasDerivAt (fun w ↦ (A w).det) (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * d σ) z
      := by
  simp only [Matrix.det_apply']
  refine HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (σ : Equiv.Perm ι) (w : ℂ) ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A w (σ i) i)
    (A' := fun (σ : Equiv.Perm ι) ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * d σ) ?_
  intro σ _
  exact (hd σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem matrix_path_entry_deriv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ} {X :
    Matrix ι ι ℂ} {z : ℂ} (hd : HasDerivAt A X z) (i j : ι) :
    HasDerivAt (fun w ↦ A w i j) (X i j) z := by
  let P : Matrix ι ι ℂ →L[ℂ] ℂ :=
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact (P.hasFDerivAt (x := A z)).comp_hasDerivAt z hd

theorem matrix_exp_line_deriv_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const X (0 : ℂ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

end BMSZ.Counting.Analytic
