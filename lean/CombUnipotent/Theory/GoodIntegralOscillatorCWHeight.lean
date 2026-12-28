import CombUnipotent.Theory.SiegelLengthExact
import CombUnipotent.Theory.GoodIntegralOscillatorCWReflect

/-! # Closed invariant chains in an injectively mapped smooth module -/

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

theorem bot_closed (A : Theory.Action R.G) : Subrepresentation (operators A) ⊥ :=
  ⟨isClosed_singleton,fun g x hx ↦ by
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]⟩

theorem top_closed (A : Theory.Action R.G) : Subrepresentation (operators A) ⊤ :=
  ⟨isClosed_univ,fun _ _ _ ↦ Submodule.mem_top⟩

theorem push_zero : push f ⊥ = ⊥ := by
  unfold push
  rw [Submodule.map_bot]
  exact bot_unique (Submodule.topologicalClosure_minimal _ le_rfl (bot_closed B).1)

variable {N : Submodule ℂ A.V} {l n : ℕ}

theorem last_sub (h : Chain (operators A) ⊥ N n) :
    Subrepresentation (operators A) N := by
  cases h with
  | start h => exact h
  | step _ _ h => exact h

include a b m e hi

theorem push_chain (h : Chain (operators A) ⊥ N n) :
    Chain (operators B) ⊥ (push f N) n := by
  induction h with
  | start =>
    rw [push_zero]
    exact .start (bot_closed _)
  | step h he hc ih =>
    refine ih.step ⟨Submodule.topologicalClosure_mono (Submodule.map_mono he.le),?_⟩
      (push_sub f e hc)
    exact fun hn ↦ he.not_ge (reflects a b m f e hi hc (last_sub h) hn)

theorem bounded (h : AtMost (operators B) l) : AtMost (operators A) l := by
  intro n hn
  obtain ⟨u,hu,hle,_⟩ := SiegelLength.extend (push_chain a b m f e hi hn)
    (top_closed B) le_top
  exact hle.trans (h u hu)

theorem proper_bound (h : AtMost (operators B) l) (hn : push f ⊤ ≠ ⊤)
    (hs : Chain (operators A) ⊥ ⊤ n) : n < l :=
  h (n+1) ((push_chain a b m f e hi hs).step (lt_top_iff_ne_top.mpr hn) (top_closed B))

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
