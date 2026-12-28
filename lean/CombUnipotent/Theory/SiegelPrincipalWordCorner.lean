import CombUnipotent.Theory.SiegelJetLie

/-! # Leading corners and upper triangular right factors -/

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

def corner (h : r ≤ m) (Z : Mat m) : Mat r :=
  Z.submatrix (Fin.castLEEmb h) (Fin.castLEEmb h)

def Upper (X : Mat m) : Prop := ∀ i j, j < i → X i j = 0

theorem one (h : r ≤ m) : corner h 1 = 1 := Matrix.submatrix_one_embedding _

theorem product (h : r ≤ m) (Z : Mat m) (u : Upper X) :
    corner h (Z*X) = corner h Z * corner h X := by
  let e := Fin.castLEEmb h
  ext i j
  change (Z*X) (e i) (e j) = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  have hx : ∑ k ∈ Finset.univ.map e, Z (e i) k * X k (e j) =
      ∑ k, Z (e i) k * X k (e j) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hu : ¬k.val < r := fun h ↦ hk (Finset.mem_map.mpr ⟨⟨k.val,h⟩,Finset.mem_univ _,rfl⟩)
    have hj : e j < k := Fin.lt_def.mpr ( lt_of_lt_of_le (show (e j).val < r from j.isLt) (not_lt.mp hu))
    rw [u _ _ hj,mul_zero]
  rw [← hx,Finset.sum_map]
  rfl

theorem perturb (h : r ≤ m) (Z : Mat m) (u : Upper X) (t : ℝ) :
    corner h (Z + t • (Z*X)) = corner h Z * (1 + t • corner h X) := by
  rw [mul_add,mul_one,mul_smul_comm,← product h Z u]
  rfl

theorem constant (h : r ≤ m) (X : Mat m) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • corner h X).det) (corner h X).trace 0 := by
  apply Fock.jacobi_one
  · rw [zero_smul,add_zero]
  intro i j
  simp only [Matrix.add_apply,Matrix.smul_apply]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id (0:ℝ)).smul_const (corner h X i j)).const_add ((1 : Mat r) i j))

end BMSZ.Theory.SiegelPrincipalWord
