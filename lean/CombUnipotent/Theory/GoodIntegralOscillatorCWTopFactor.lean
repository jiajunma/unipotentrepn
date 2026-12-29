import CombUnipotent.Theory.GoodIntegralOscillatorCWHeight

/-! # A simple quotient from a bounded strict filtration -/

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


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual
variable (a : Object R A) (b : Object R B) (m : LiftMultiplicity R)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) (hi : Function.Injective f)

variable {l : ℕ}

theorem last_proper [Nontrivial A.V] (h : AtMost (operators A) l) :
    ∃ M, Subrepresentation (operators A) M ∧ ProperMax A M := by
  let P (n : ℕ) := ∃ M, Chain (operators A) ⊥ M n ∧ M < ⊤
  have h₀ : P 0 := ⟨⊥,.start (bot_closed _),bot_lt_top⟩
  let d := Nat.findGreatest P l
  obtain ⟨M,t,hm⟩ := show P d from Nat.findGreatest_spec (Nat.zero_le l) h₀
  refine ⟨M,last_sub t,hm,fun N s he ↦ ?_⟩
  by_contra hn
  have u := lt_top_iff_ne_top.mpr hn
  have hl := h _ ((t.step he s).step u (top_closed A))
  have hP : P (d+1) := ⟨N,t.step he s,u⟩
  have : d+1 ≤ d := Nat.le_findGreatest (by omega : d+1 ≤ l) hP
  omega

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
