import CombUnipotent.Theory.SiegelPrincipalWordCorner

/-! # The principal word and its holomorphic extension to all matrices -/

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

theorem bound (x : Fin n → ℕ) (j : ℕ) : height x j ≤ n :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ,Fintype.card_fin])

def polynomial (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ) (Z : Mat m) : ℂ :=
  ∏ j ∈ Finset.range N, (corner ((bound x j).trans h) Z).det

theorem identity (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ) : polynomial h x N 1 = 1 := by
  simp only [polynomial,one,Matrix.det_one,Finset.prod_const_one]

theorem finite {ι : Type} (s : Finset ι) (f : ι → Mat m → ℂ)
    (h : ∀ i, ContDiff ℂ ∞ (f i)) : ContDiff ℂ ∞ (fun Z ↦ ∏ i ∈ s, f i Z) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s hi hs =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul hs

theorem analytic (h : r ≤ m) : ContDiff ℂ ∞ (fun Z ↦ (corner h Z).det) := by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply finite
  intro i
  let e := Fin.castLEEmb h
  exact (Matrix.entryLinearMap ℂ ℂ (e (σ i)) (e i)).toContinuousLinearMap.contDiff

theorem smooth (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ) : ContDiff ℂ ∞ (polynomial h x N) :=
  finite _ _ fun _ ↦ analytic _

end BMSZ.Theory.SiegelPrincipalWord
