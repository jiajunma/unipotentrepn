import CombUnipotent.Analysis.NativeRallisSpectrumCircle

/-! # Tangent matrices and the determinant exponent along a diagonal circle -/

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

theorem begin_turn : Motion.start (fun t i j ↦ turn r t i j) := by
  intro i j
  by_cases h : i = j <;> simp [turn_zero,h]

theorem tangent_turn : Motion.tangent (fun t i j ↦ turn r t i j) (I • basic r r) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * I)) I 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).cexp
  intro i j
  by_cases h : i = j
  · subst j
    by_cases hi : i = r
    · simp only [turn,Matrix.diagonal_apply_eq,scalar,ite_eq_left hi,Pi.smul_apply,basic,
        and_self,smul_eq_mul,mul_one]
      exact hd
    simpa [turn,scalar,hi,basic] using hasDerivAt_const (𝕜 := ℝ) 0 (1:ℂ)
  have h' : ¬ (i = r ∧ j = r) := fun e ↦ h (e.1.trans e.2.symm)
  simpa [turn,Matrix.diagonal_apply,h,h',basic] using hasDerivAt_const (𝕜 := ℝ) 0 (0:ℂ)

theorem tangent_det (b : ℤ) :
    HasDerivAt (fun t ↦ (turn r t).det ^ b) ((b:ℂ) * I) 0 := by
  simp only [turn_det,← Complex.exp_intCast_mul]
  simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).const_mul (b:ℂ)).cexp

end Circles
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
