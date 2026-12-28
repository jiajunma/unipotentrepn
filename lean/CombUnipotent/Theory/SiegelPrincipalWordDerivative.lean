import CombUnipotent.Theory.SiegelPrincipalWordPolynomial

/-! # Derivative of the principal word, including singular points -/

noncomputable section

namespace BMSZ.Theory.SiegelPrincipalWord
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator

variable {m n r N : ℕ} {b : Bool} {Q : Form (Fin m) b} {x : Fin n → ℕ}
  {i j : Fin m} {X Y Z : Mat m}

variable (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ)

def traceSum (X : Mat m) : ℂ :=
  ∑ j ∈ Finset.range N, (corner ((bound x j).trans h) X).trace

theorem factor (Z : Mat m) (u : Upper X) (t : ℝ) :
    polynomial h x N (Z + t • (Z*X)) =
      polynomial h x N Z * ∏ j ∈ Finset.range N,
        (1 + t • corner ((bound x j).trans h) X).det := by
  simp only [polynomial,perturb _ Z u,Matrix.det_mul,Finset.prod_mul_distrib]

theorem variation (X : Mat m) :
    HasDerivAt (fun t : ℝ ↦ ∏ j ∈ Finset.range N,
        (1 + t • corner ((bound x j).trans h) X).det) (traceSum h x N X) 0 := by
  have hd := HasDerivAt.fun_finsetProd (u := Finset.range N)
    (f := fun j (t : ℝ) ↦ (1 + t • corner ((bound x j).trans h) X).det)
    (f' := fun j ↦ (corner ((bound x j).trans h) X).trace)
    (fun _ _ ↦ constant _ X)
  simpa only [traceSum,zero_smul,add_zero,Matrix.det_one,Finset.prod_const_one,one_smul] using hd

theorem derivative (Z : Mat m) (u : Upper X) :
    SiegelJet.right X (polynomial h x N) Z = traceSum h x N X * polynomial h x N Z := by
  have ht : HasDerivAt (fun t : ℝ ↦ Z + t • (Z*X)) (Z*X) 0 := by
    simpa only [id_eq,one_smul] using! (((hasDerivAt_id (0:ℝ)).smul_const (Z*X)).const_add Z)
  have hf := ((((smooth h x N).differentiable (by simp) _).hasFDerivAt).restrictScalars ℝ
    ).comp_hasDerivAt 0 ht
  have hd := (variation h x N X).const_mul (polynomial h x N Z)
  simp only [zero_smul,add_zero] at hf
  simp only [← factor h x N Z u] at hd
  rw [mul_comm]
  exact hf.unique hd

end BMSZ.Theory.SiegelPrincipalWord
