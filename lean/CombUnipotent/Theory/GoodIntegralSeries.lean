import CombUnipotent.Theory.GoodIntegralPositive
import CombUnipotent.Theory.LiftPlan

/-! # Compatible integral normalizations through every row of (3.16) -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

variable {S A : Stage} {n : ℕ} {X : Smooth A} {T : Theta S X n}
  {b : Witness X} {I : T.Integral b}

namespace Descends
variable {w : Witness T.rep}

theorem change (h : Descends I w) (J : T.Integral b) : Descends J w := by
  intro x y
  rw [← J.matrix.unique _ I.matrix.continuous_form I.matrix.formula]
  exact h x y

theorem unique (h : Descends I w) {v : Witness T.rep} {J : T.Integral b}
    (k : Descends J v) : metric w = metric v := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro c
  obtain ⟨x,rfl⟩ := (differences T.Ω T.input).mkQ_surjective a
  obtain ⟨y,rfl⟩ := (differences T.Ω T.input).mkQ_surjective c
  exact (h.change J x y).trans (k x y).symm

end Descends

variable (M : LiftPlan) {xs : DualPart} (p : Paint (n :: xs))

def seed (p : Paint []) : Witness (M.rep p) :=
  (M.seed p).choose_spec.2.choose.witness (small_rank (Stage.empty_size (M.labels p).rows))

theorem row (b : Witness (M.rep p.tail)) :
    ∃ w : Witness (M.rep p), ∀ I : (M.next p).Integral b, Descends I w := by
  obtain ⟨⟨I⟩,h⟩ := M.integral p b
  obtain ⟨w,d⟩ := descends ((M.series p.tail).verified.1.induction.2.1) (h I)
  exact ⟨w,d.change⟩

/-- Choose one compatible family of forms. The functional on each row
uses the form constructed on its own tail, including the compact seed. -/
def chain : {ys : DualPart} → (u : Paint ys) → Witness (M.rep u)
  | [], u => seed M u
  | _ :: _, u => (row M u (chain u.tail)).choose

theorem initial (u : Paint []) : chain M u = seed M u := by rw [chain]

theorem step (I : (M.next p).Integral (chain M p.tail)) : Descends I (chain M p) := by
  rw [chain]
  exact (row M p _).choose_spec I

end BMSZ.Theory.GoodIntegral
