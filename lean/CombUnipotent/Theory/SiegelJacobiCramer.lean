import CombUnipotent.Theory.SiegelSymmetricPrincipal
import CombUnipotent.Theory.GoodIntegralOscillatorPfProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Algebraic Jacobi formula for polynomial matrix derivations -/

noncomputable section

namespace BMSZ.Theory.SiegelJacobi
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable [DecidableEq κ]

omit [Fintype ι] in
theorem cramer_sum (A B : Matrix κ κ (Poly ι)) :
    (A.adjugate * B).trace = ∑ i, (A.updateCol i (B.col i)).det := by
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
  rfl

omit [Fintype ι] in
theorem replace (A B : Matrix κ κ (Poly ι)) (i : κ) (σ : Equiv.Perm κ) :
    (∏ j, A.updateCol i (B.col i) (σ j) j) =
      B (σ i) i * ∏ j ∈ Finset.univ.erase i, A (σ j) j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Matrix.updateCol_apply,ite_eq_left rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Matrix.updateCol_apply,ite_eq_right (Finset.mem_erase.mp hj).1]

omit [Fintype ι] in
theorem derivative (D : Poly ι →+ Poly ι)
    (h₁ : D 1 = 0) (h : ∀ p q, D (p*q) = D p * q + p * D q)
    (A B : Matrix κ κ (Poly ι)) (he : ∀ i j, D (A i j) = B i j) :
    D A.det = (A.adjugate * B).trace := by
  rw [cramer_sum,Matrix.det_apply,map_sum]
  simp only [Units.smul_def,map_zsmul,Skew.Pf.product_rule _ h₁ h,he,Finset.smul_sum,
    Matrix.det_apply,replace]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  congr 1
  apply Finset.prod_congr _ (fun _ _ ↦ rfl)
  ext
  simp

omit [Fintype ι] in
theorem partial_det (u : ι) (A B : Matrix κ κ (Poly ι)) (he : ∀ i j, pderiv u (A i j) = B i j) :
    pderiv u A.det = (A.adjugate * B).trace :=
  derivative (pderiv u).toLinearMap.toAddMonoidHom pderiv_one (fun _ _ ↦ pderiv_mul) A B he

def first (u : ι → ι → ℂ) : Poly ι →+ Poly ι where
  toFun := field u
  map_zero' := by simp [field]
  map_add' _ _ := by simp only [field,map_add,add_mul,smul_add,Finset.sum_add_distrib]

theorem congruence (u : ι → ι → ℂ) (A L : Matrix κ κ (Poly ι))
    (he : ∀ i j, field u (A i j) = (L * A + A * Lᵀ) i j) :
    field u A.det = (2:ℂ) • (L.trace * A.det) := by
  have h₁ : first u 1 = 0 := by change field u 1 = _; simp [field]
  rw [show field u A.det = first u A.det from rfl,derivative _ h₁ (field_product u) A _ he,
    mul_add,trace_add,← mul_assoc,trace_mul_cycle,mul_adjugate,← mul_assoc,adjugate_mul,
    smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,trace_smul,trace_smul,
    trace_transpose,smul_eq_mul,mul_comm A.det,two_smul]

end BMSZ.Theory.SiegelJacobi
