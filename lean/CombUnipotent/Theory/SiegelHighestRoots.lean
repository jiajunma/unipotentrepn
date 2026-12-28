import CombUnipotent.Theory.SiegelHighestWeight

/-! # Counting the upper triangular generators with the paired-root correction -/

noncomputable section

namespace BMSZ.Theory.SiegelHighest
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

open scoped Matrix
open SiegelCasimir
variable {m n : ℕ} {b : Bool} {x : Fin n → ℕ} {i j : Fin m}

def above (b : Bool) (i j : Fin m) : ℂ :=
  if i < j then 1 - (if j = i.rev then SiegelGenerator.sign b else 0) else 0

def count (b : Bool) (i : Fin m) : ℂ :=
  i.rev.val - (if i < i.rev then SiegelGenerator.sign b else 0)

theorem row (b : Bool) (i : Fin m) :
    ∑ j, above b i j = count b i := by
  have h : Finset.univ.filter (i < ·) = Finset.Ioi i := by ext; simp
  rw [count]
  unfold above
  rw [← Finset.sum_filter,h,Finset.sum_sub_distrib,Finset.sum_const,Fin.card_Ioi,
    Finset.sum_ite_eq']
  simp only [Finset.mem_Ioi,nsmul_eq_mul,mul_one,Fin.val_rev]
  congr 2
  omega

theorem reflect (b : Bool) (i j : Fin m) : above b j i = above b i.rev j.rev := by
  have h : i.rev < j.rev ↔ j < i := by
    rw [Fin.lt_def,Fin.val_rev,Fin.val_rev,Fin.lt_def]
    omega
  simp only [above,h,Fin.rev_rev,eq_comm (a := j.rev) (b := i)]

theorem column (b : Bool) (i : Fin m) :
    ∑ j, above b j i = count b i.rev := by
  rw [← row,← Equiv.sum_comp Fin.revPerm (above b i.rev)]
  exact Finset.sum_congr rfl fun j _ ↦ reflect b i j

def contribution (b : Bool) (x : Fin n → ℕ) (i j : Fin m) : ℂ :=
  (if j = i then weight x i * weight x i else 0) +
  (weight x i - weight x j) * above b i j

def sumFactor (b : Bool) (x : Fin n → ℕ) (i : Fin m) : ℂ :=
  weight x i + count b i - count b i.rev

theorem flatten (b : Bool) (x : Fin n → ℕ) :
    (∑ i : Fin m, ∑ j, contribution b x i j) = ∑ i : Fin m, weight x i * sumFactor b x i := by
  simp only [contribution,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm (f := fun i j ↦ weight x j * above b i j)]
  simp only [sumFactor,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,row,column,add_sub_assoc]

end BMSZ.Theory.SiegelHighest
