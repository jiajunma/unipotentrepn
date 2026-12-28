import CombUnipotent.Theory.SiegelDeterminantPoint

/-! # The grade dimension and the signs in the C and metaplectic rows -/

noncomputable section

namespace BMSZ.Theory.SiegelDeterminant
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
open Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
open Orbit Orbit.SYD SiegelBoundary SiegelFrobenius
variable (hs : P.s = .C ∨ P.s = .M) (i : Cases P.s P.xs)

include hs

include i in
theorem signs : P.R.space.ε = 1 ∧ P.R.space.d = 1 := by
  have hε : P.R.space.ε = -(P.family.S i).space.ε :=
    (P.family.d i).D₀.howe.symm.ε_eq
  have hd : P.R.space.d = -(P.family.S i).space.d :=
    (P.family.d i).D₀.howe.symm.d_eq
  rw [hε,hd,(P.family.S i).native.matched.eps,(P.family.S i).native.matched.d,
    Analysis.Polar.Lie.sign,Analysis.Polar.Lie.diagonal,Analysis.Polar.Lie.grading,P.family.kind]
  rcases hs with h|h <;> simp [h]

theorem dimension : finrank ℂ (P.family.S i).V < finrank ℂ (Fock.P P.R.space) := by
  have h₁ : finrank ℂ (P.family.S i).V = P.xs.sum := by
    rw [← SiegelVacuum.size P.setup i P.family,← (P.family.S i).space.gradingSignature_sum,
      (P.family.S i).native.matched.signature]
    rfl
  have h₂ : (P.R.sig.dim : ℝ) = 2 * ((P.xs.sum : ℝ)+1) := by
    rw [SiegelCharacter.ambient P.setup (Submodule.zero_mem _) P.family i]
    rcases hs with h|h <;> rw [h] <;> rfl
  have h₃ : P.R.sig.dim = 2 * (P.xs.sum + 1) := by exact_mod_cast h₂
  rw [h₁,← (nativeFrame (plane P)).grade.finrank_eq]
  change P.xs.sum < finrank ℂ (plane P).X
  have := (plane P).dim_X
  omega

theorem balanced_pair : i.val.1 = eqPair (P.xs.sum/2) := by
  have ht : i.val ∈ SectionTen.tests P.s P.xs.sum := i.prop
  have hh : ¬ oddFree P.s := by rcases hs with h|h <;> simp [oddFree,h]
  simp only [SectionTen.tests,ite_eq_right hh,Finset.mem_product,Finset.mem_singleton] at ht
  exact ht.1

theorem vacuum_fixed (a : P.R.native.K) : vacuum (P.family.d i) a.val = 1 := by
  have he : imbalance (P.family.S i).sig = (i.val.1.1 : ℤ) - i.val.1.2 :=
    congrArg (fun z : Signs ↦ (z.1 : ℤ) - z.2) (P.family.signs i)
  rw [compact_value _ (P.family.phase i) a.prop,he,balanced_pair P hs i]
  simp [eqPair,show Symplectic.Two.exponent P.R.sig.kind 0 = 0 by cases P.R.sig.kind <;> rfl]

end BMSZ.Theory.SiegelDeterminant
