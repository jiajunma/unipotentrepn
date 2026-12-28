import CombUnipotent.Theory.SiegelBasisPlane

/-! # The actual doubled form and degree in the three rows -/

noncomputable section

namespace BMSZ.Theory.SiegelBasis
open BMSZ.Theory Analysis
open scoped Classical ComplexConjugate Matrix
open Module SiegelGenerator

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

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open SiegelResidual GoodIntegral.OscillatorChoice.Rallis
variable (P : SiegelProblem)


variable {b : Bool}

theorem signs (h : SiegelWitt.Row P b) :
    P.R.space.ε = SiegelGenerator.sign b ∧ P.R.space.d = 1 := by
  let i := P.factors.k
  have hε : P.R.space.ε = -(P.family.S i).space.ε :=
    (P.family.d i).D₀.howe.symm.ε_eq
  have hd : P.R.space.d = -(P.family.S i).space.d :=
    (P.family.d i).D₀.howe.symm.d_eq
  rw [hε,hd,(P.family.S i).native.matched.eps,(P.family.S i).native.matched.d,
    Analysis.Polar.Lie.sign,Analysis.Polar.Lie.diagonal,Analysis.Polar.Lie.grading,P.family.kind]
  cases b
  · rcases (show P.s = .C ∨ P.s = .M from h) with hs|hs <;> simp [hs,SiegelGenerator.sign]
  rw [show P.s = .Dstar from h]
  simp [SiegelGenerator.sign]

theorem dimension (h : SiegelWitt.Row P b) :
    finrank ℂ P.factors.chart.frame.native.X = degree b (P.xs.sum/2) := by
  have h₂ := P.factors.chart.frame.native.dim_X
  have h₃ := SiegelCharacter.ambient P.setup (Submodule.zero_mem _) P.family P.factors.k
  cases b with
  | false =>
    have hs : P.s = .C ∨ P.s = .M := h
    have hp := (parameters P (hs.imp_right Or.inl)).2
    have he : (P.R.sig.dim : ℝ) = 2 * ((P.xs.sum : ℝ)+1) := by
      rw [h₃]
      rcases hs with e|e <;> rw [e] <;> rfl
    have hd : P.R.sig.dim = 2 * (P.xs.sum+1) := by exact_mod_cast he
    change finrank ℂ P.factors.chart.frame.native.X = 2 * (P.xs.sum/2)+1
    omega
  | true =>
    have hs : P.s = .Dstar := h
    have hp := (parameters P (.inr (.inr hs))).2
    have he : (P.R.sig.dim : ℝ) = 2 * (P.xs.sum : ℝ) := by rw [h₃,hs]; rfl
    have hd : P.R.sig.dim = 2 * P.xs.sum := by exact_mod_cast he
    change finrank ℂ P.factors.chart.frame.native.X = 2 * (P.xs.sum/2)
    omega


def standard (b : Bool) (n : ℕ) : Form (Fin (degree b n)) b :=
  form (m := degree b n) rfl

theorem exists_basis (h : SiegelWitt.Row P b) :
    Nonempty (SiegelWitt.Basis P.factors.chart (standard b (P.xs.sum/2))) :=
  plane _ rfl (signs P h).1 (signs P h).2 (dimension P h)

end BMSZ.Theory.SiegelBasis
