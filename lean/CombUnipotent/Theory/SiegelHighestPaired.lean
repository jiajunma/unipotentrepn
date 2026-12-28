import CombUnipotent.Theory.SiegelHighestScalar

/-! # Transpose of a matrix unit in a paired weight basis -/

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

/-- Ordering of a weight basis. Entries on the anti-diagonal may
have arbitrary phases compatible with the two forms. -/
def Paired (Q : Form (Fin m) b) : Prop := ∀ i j, j ≠ i.rev → Q.J i j = 0

namespace Paired
variable (u : Paired Q)
include u

theorem nonzero (i : Fin m) : Q.J i i.rev ≠ 0 := by
  intro h
  have he : (Q.J * Q.T) i i = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = i.rev
    · rw [hj,h,zero_mul]
    rw [u _ _ hj,zero_mul]
  rw [Q.right,Matrix.one_apply_eq] at he
  exact one_ne_zero he

theorem entry (i j : Fin m) :
    (SiegelGenerator.unit i j)ᵀ * Q.J =
      Q.J * ((Q.J i i.rev / Q.J j j.rev) • SiegelGenerator.unit j.rev i.rev) := by
  rw [SiegelGenerator.unit,Matrix.transpose_single,mul_smul_comm]
  ext a c
  rw [Matrix.smul_apply,SiegelGenerator.unit]
  by_cases hc : c = i.rev
  · subst c
    rw [Matrix.mul_single_apply_same,mul_one]
    by_cases ha : a = j
    · subst a
      rw [Matrix.single_mul_apply_same,one_mul,smul_eq_mul,div_mul_cancel₀ _ (u.nonzero _)]
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha,u _ _ (fun e ↦ ha (Fin.rev_injective e.symm)),
      smul_zero]
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc,smul_zero]
  by_cases ha : a = j
  · subst a
    rw [Matrix.single_mul_apply_same,u _ _ hc,mul_zero]
  rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha]

theorem transpose (i j : Fin m) :
    Q.sharp (SiegelGenerator.unit i j) =
      (Q.J i i.rev / Q.J j j.rev) • SiegelGenerator.unit j.rev i.rev := by
  rw [Q.value,mul_assoc,u.entry,← mul_assoc,Q.left,one_mul]

theorem diagonal (i : Fin m) :
    Q.sharp (SiegelGenerator.unit i i) = SiegelGenerator.unit i.rev i.rev := by
  rw [u.transpose,div_self (u.nonzero i),one_smul]

theorem paired (i : Fin m) :
    Q.sharp (SiegelGenerator.unit i.rev i) =
      SiegelGenerator.sign b • SiegelGenerator.unit i.rev i := by
  have hs := congrArg (fun T : Matrix _ _ ℂ ↦ T i i.rev) Q.symmetry
  change Q.J i.rev i = SiegelGenerator.sign b * Q.J i i.rev at hs
  rw [u.transpose,Fin.rev_rev,hs,mul_div_cancel_right₀ _ (u.nonzero _)]

end Paired

end BMSZ.Theory.SiegelHighest
