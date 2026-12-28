import CombUnipotent.Theory.SiegelHighestPaired

/-! # Bracket of opposite compact roots -/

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

variable {Q : Form (Fin m) b}

open SiegelInvariant

def comm (A B : Matrix (Fin m) (Fin m) ℂ) := A * B - B * A

theorem skew_comm (Q : Form (Fin m) b) (A B : Matrix (Fin m) (Fin m) ℂ) :
    comm (skew_map Q A) (skew_map Q B) =
      skew_map Q (comm A B - comm A (Q.sharp B)) := by
  simp only [comm,skew_map,LinearMap.sub_apply,LinearMap.id_apply,map_sub,Q.reverse,Q.square,
    mul_sub,sub_mul]
  abel

theorem diagonal_comm (i j : Fin m) :
    comm (SiegelGenerator.unit i j) (SiegelGenerator.unit j i) =
      SiegelGenerator.unit i i - SiegelGenerator.unit j j := by
  simp only [comm,SiegelGenerator.unit,Matrix.single_mul_single_same,one_mul]

namespace Paired
variable (u : Paired Q)
include u

theorem mixed (i j : Fin m) :
    comm (SiegelGenerator.unit i j) (Q.sharp (SiegelGenerator.unit j i)) =
      (if j = i.rev then SiegelGenerator.sign b else 0) •
        (SiegelGenerator.unit i i - SiegelGenerator.unit j j) := by
  by_cases hj : j = i.rev
  · subst j
    rw [ite_eq_left rfl,u.paired,← diagonal_comm]
    simp only [comm,mul_smul_comm,smul_mul_assoc,smul_sub]
  have hi : j.rev ≠ i := fun e ↦ hj (by rw [← e,Fin.rev_rev])
  rw [u.transpose,ite_eq_right hj,zero_smul,comm,mul_smul_comm,smul_mul_assoc]
  simp only [SiegelGenerator.unit,Matrix.single_mul_single_of_ne _ _ _ _ hj,
    Matrix.single_mul_single_of_ne _ _ _ _ hi,smul_zero,sub_zero]

theorem bracket (i j : Fin m) (h : i < j) :
    comm (Q.root i j) (Q.root j i) = above b i j • (Q.root i i - Q.root j j) := by
  rw [← SiegelInvariant.root,← SiegelInvariant.root,skew_comm,u.mixed,diagonal_comm]
  simp only [above,ite_eq_left h,sub_smul,one_smul,map_sub,map_smul,SiegelInvariant.root]

end Paired

end BMSZ.Theory.SiegelHighest
