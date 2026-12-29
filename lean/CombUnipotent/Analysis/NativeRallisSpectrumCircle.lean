import CombUnipotent.Analysis.NativeRallisSpectrumCriterion

/-! # Diagonal circles on skew matrix coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {V W : Submodule ℂ Y.X}

open Theory.SiegelBarrier (pair definite adjoint)

open Tube Fischer Fischer.Skew Fischer.Skew.Compact
open scoped Matrix
open Complex (I)
variable {n : ℕ}

namespace Circles
variable (r : Point (Fin n))

def scalar (t : ℝ) (j : Point (Fin n)) : ℂ :=
  if j = r then Complex.exp (t * I) else 1

def turn (t : ℝ) : MatrixSpace n := Matrix.diagonal (scalar r t)

theorem turn_zero : turn r 0 = 1 := by
  have h : scalar r 0 = 1 := by funext j; simp [scalar]
  rw [turn,h]; rfl

theorem turn_mul (t s : ℝ) : turn r (t+s) = turn r t * turn r s := by
  rw [turn,turn,turn,Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = r <;> simp [scalar,h,add_mul,Complex.exp_add]

theorem turn_star (t : ℝ) : (turn r t)ᴴ = turn r (-t) := by
  rw [turn,turn,Matrix.diagonal_conjTranspose]
  congr 1
  funext j
  by_cases h : j = r <;> simp [scalar,h,← Complex.exp_conj]

theorem turn_unit (t : ℝ) : turn r t ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change turn r t * (turn r t)ᴴ = 1
  rw [turn_star,← turn_mul,add_neg_cancel,turn_zero]

theorem turn_det (t : ℝ) : (turn r t).det = Complex.exp (t*I) := by
  rw [turn,Matrix.det_diagonal,Finset.prod_eq_single r]
  · simp [scalar]
  · intro j _ h
    simp [scalar,h]
  · simp

theorem turn_cont (j k : Point (Fin n)) : Continuous (fun t ↦ turn r t j k) := by
  simp only [turn,Matrix.diagonal_apply,scalar]
  split_ifs <;> fun_prop

end Circles
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
