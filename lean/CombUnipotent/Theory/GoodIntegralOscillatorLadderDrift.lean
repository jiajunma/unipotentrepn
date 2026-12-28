import CombUnipotent.Theory.GoodIntegralOscillatorLadderPull

/-! # The tangent of real diagonal motion as a difference of two squares -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

def coordinate (v : Coord n) (u : Model n) := (-I/2) • momentum v (position v u)

theorem coordinate_apply (v : Coord n) (u : Model n) (x : Coord n) :
    coordinate v u x = fderiv ℝ u x (dot v x • v) := by
  change (-I/2) * momentum v (position v u) x = _
  rw [momentum_apply,position_apply,map_smul,Complex.real_smul]
  have hz : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hr : (√2:ℂ) ^ 2 = 2 := by rw [sq]; exact_mod_cast hz
  linear_combination -((dot v x : ℂ) * fderiv ℝ u x v * I ^ 2 / 2) * hr -
    ((dot v x : ℂ) * fderiv ℝ u x v) * Complex.I_sq

theorem difference {v : Coord n} (hv : dot v v = 1) (u : Model n) :
    up v (up v u) = down v (down v u) - (8 : ℂ) • coordinate v u - (4 : ℂ) • u := by
  simp only [up_eq,down_eq,map_neg,map_add,map_sub,map_smul,Schrodinger.mixed,hv,
    Complex.ofReal_one,coordinate]
  have h := congrArg (· • u) Complex.I_sq
  linear_combination (norm := module) (4:ℂ) • h

variable (B : Frame n) (t : Fin n → ℝ)

def velocity (x : Coord n) := ∑ i, t i • (dot (B.v i) x • B.v i)

def drift (u : Model n) := ∑ i, (t i : ℂ) • coordinate (B.v i) u

theorem drift_apply (u : Model n) (x : Coord n) :
    drift B t u x = fderiv ℝ u x (velocity B t x) := by
  change Kernel.point x (drift B t u) = _
  simp only [drift,velocity,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (t i : ℂ) * coordinate (B.v i) u x = _
  simp only [coordinate_apply,map_smul,Complex.real_smul]

theorem relation (u : Model n) :
    quadratic B t up u = quadratic B t down u - (8 : ℂ) • drift B t u -
      (4 * ∑ i, (t i : ℂ)) • u := by
  rw [quadratic_apply,quadratic_apply,drift,smul_sum,mul_sum,sum_smul,
    ← sum_sub_distrib,← sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [difference (B.unit i)]
  module

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
