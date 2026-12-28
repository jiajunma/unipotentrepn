import CombUnipotent.Theory.SiegelComponentGrading

/-! # Odd eigenspace dimension and the actual determinant twist -/

noncomputable section

namespace BMSZ.Theory.SiegelComponent
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open Orbit Orbit.SYD
variable (P : SiegelProblem) (hs : P.s = .C ∨ P.s = .M)
include hs

theorem continuous : Continuous (determinant P.R) := by
  let z := (eqPair (P.xs.sum/2),true)
  have hz : z ∈ SectionTen.tests P.s P.xs.sum := by
    rcases hs with e|e <;> simp [z,e,SectionTen.tests,oddFree]
  let j : Cases P.s P.xs := ⟨z,hz⟩
  have h := (P.family.χ j).cont
  rw [P.twist j,ite_eq_left (show j.val.2 = true from rfl)] at h
  exact h.comp continuous_subtypeVal

theorem negative_rank : P.R.space.gradingSignature.2 = P.xs.sum+1 := by
  have h₂ : (P.R.sig.dim : ℝ) = 2 * ((P.xs.sum : ℝ)+1) := by
    rw [SiegelCharacter.ambient P.setup (Submodule.zero_mem _) P.family P.factors.k]
    rcases hs with h|h <;> rw [h] <;> rfl
  have h₃ : P.R.sig.dim = 2 * (P.xs.sum + 1) := by exact_mod_cast h₂
  have h₄ : P.R.space.gradingSignature.1 = P.xs.sum+1 := by
    change finrank ℂ (Fock.P P.R.space) = _
    rw [← (nativeFrame (SiegelBoundary.plane P)).grade.finrank_eq]
    change finrank ℂ (SiegelBoundary.plane P).X = _
    have := (SiegelBoundary.plane P).dim_X
    omega
  have h₅ : P.R.space.gradingSignature.1 + P.R.space.gradingSignature.2 = P.R.sig.dim := by
    rw [P.R.native.matched.signature]
    rfl
  omega

theorem negative : determinant P.R (grading P.R) = -1 := by
  have hd := (SiegelDeterminant.signs P hs P.factors.k).2
  change Fock.full (rep P.R (grading P.R).val) = -1
  rw [represented,inverter_det P.R.space hd,negative_rank P hs,
    (parameters P (hs.imp_right Or.inl)).2,pow_succ,pow_mul]
  simp

def interchange : Interchange P.R where
  k := grading P.R
  square := square (P.family.phase P.factors.k).large
    (SiegelDeterminant.signs P hs P.factors.k).2
  center := central (P.family.phase P.factors.k).large
    (SiegelDeterminant.signs P hs P.factors.k).2
  neg := negative P hs

end BMSZ.Theory.SiegelComponent
