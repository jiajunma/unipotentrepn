import CombUnipotent.Analysis.IntegralTenPaint

/-! # The actual row and both twists of the comparison program -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
open DualPart _root_.Quaternionic
variable {S A : Stage} {x : ℕ} {xs : DualPart}

namespace Paint

def before : Paint xs → Bool
  | .plain τ w _ _ => Ordinary.pre τ.γ w
  | .symp .. | .orth .. => false

def after : Paint xs → Bool
  | .plain τ _ _ _ => Ordinary.post τ.γ τ.epsilon
  | .symp .. | .orth .. => false

variable (p : Paint (x :: xs))
  (h : p.Realizes S) (a : p.tail.Realizes A) (hn : 2 ≤ S.sig.dim)
include h a hn

def program : Program S A := by
  have hs := h.successor a
  cases p with
  | plain τ w hτ ht =>
    exact Ordinary.program (plain_label h) (plain_label a) hs τ.isDescent_descended hn
  | symp hi t =>
    have ha := Star.labelD hi.tail (Star.descendC' hi t) a.rows a.kind a.sign a.cycle
    rw [Star.tailC] at ha
    exact Star.program (Star.labelC hi t h.rows h.kind h.sign h.cycle) ha hs hn
  | orth hi t =>
    have ha := Star.labelC hi.tail (descendExtD hi t) a.rows a.kind a.sign a.cycle
    rw [Star.tailD] at ha
    exact Star.program (Star.labelD hi t h.rows h.kind h.sign h.cycle) ha hs hn

theorem twists :
    (p.program h a hn).before = p.before ∧ (p.program h a hn).after = p.after := by
  cases p <;> exact ⟨rfl,rfl⟩

theorem lifted :
    p.cycle = outputMap p.after
      (liftMap p.kind p.sign (source p.tail.cycle p.before)) ∧ p.cycle ≠ 0 := by
  have ht := p.twists h a hn
  have he := (p.program h a hn).step
  rw [h.cycle,h.kind,h.sign,a.cycle,ht.1,ht.2] at he
  exact ⟨he,h.cycle ▸ (p.program h a hn).visible⟩

end Paint

end InductionStep

end BMSZ.Analysis.SectionTen
