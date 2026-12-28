import CombUnipotent.Theory.GoodIntegralOscillatorLadderPull

/-! # Real diagonal coordinates in the oscillator recurrence -/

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

def sech (a : ℝ) := 2*a / (1+a^2)
def tanh (a : ℝ) := (a^2-1) / (1+a^2)

theorem first_identity (a : ℝ) : sech a + a * tanh a = a := by
  unfold sech tanh
  have h : 0 < 1+a^2 := by positivity
  field_simp
  ring

theorem second_identity (a : ℝ) : sech a * a - tanh a = 1 := by
  unfold sech tanh
  have h : 0 < 1+a^2 := by positivity
  field_simp
  ring

structure Axis (B : Frame n) (a : Fin n → ℝ) (P : Coord n ≃L[ℝ] Coord n) : Prop where
  pos : ∀ i, 0 < a i
  self : ∀ v w, dot v (P w) = dot (P v) w
  eigen : ∀ i, P (B.v i) = a i • B.v i

namespace Axis

variable {B : Frame n} {a : Fin n → ℝ} {P : Coord n ≃L[ℝ] Coord n}
  {T : Implementer n} (A : Axis B a P) (h : Pullback T P)

include A h in
theorem move (i : Fin n) (u : Model n) :
    T.op (up (B.v i) u) =
      (sech (a i) : ℂ) • up (B.v i) (T.op u) + (tanh (a i) : ℂ) • T.op (down (B.v i) u) := by
  have h1 := congrArg Complex.ofReal (first_identity (a i))
  have h2 := congrArg Complex.ofReal (second_identity (a i))
  push_cast at h1 h2
  ext x
  change T.op (up (B.v i) u) x =
    (sech (a i) : ℂ) * up (B.v i) (T.op u) x + (tanh (a i) : ℂ) * T.op (down (B.v i) u) x
  simp only [h _ _,up_apply,down,annihilator_apply,h.derivative,A.self,A.eigen,
    smul_dot,map_smul,Complex.real_smul,Complex.ofReal_mul]
  linear_combination -((√2 : ℂ) * (dot (B.v i) x : ℂ) * u (P x)) * h1 +
    ((√2 : ℂ) * fderiv ℝ u (P x) (B.v i)) * h2

def step (A : Axis B a P) (h : Pullback T P) : Step T.op.toContinuousLinearMap where
  B := B
  s i := sech (a i)
  t i := tanh (a i)
  positive i := by unfold sech; have := A.pos i; positivity
  ground := h.ground
  move := A.move h

end Axis

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
