import CombUnipotent.Theory.MixedBoundLayerIntegral

/-! # Unitarity and growth by pullback from the identified quotient -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open Analysis.StarExact MeasureTheory
open _root_.ILS Orbit.MYD

open RadialPolynomial Analysis.Heisenberg
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly

variable {S A : Stage} {x : ℕ} {X : Smooth A} (T : Theta S X x)
  {b : Witness X} {Λ : T.Integral b}


set_option maxHeartbeats 1300000 in
theorem theta_witness (hp : Predecessor A) (hi : T.Identifies Λ) :
    Nonempty (Witness T.rep) := by
  obtain ⟨hl,hb⟩ := T.positive_bound b hp Λ
  obtain ⟨j,hj,hp',_⟩ := realized_quotient hl b.dense
  obtain ⟨l,_,he⟩ := hi
  let q := l.toContinuousLinearMap
  have heq : ∀ g z, q (T.output g z) = T.quotient b Λ g (q z) := he
  have bq := weighted_paired T.after.val (QuotientDual.paired (Symplectic.target T.Ω) Λ.matrix)
  have bg := (T.after.bounded _ _).mpr hb
  let W := CompletedTensor b.U (Model T.l) ⧸ Λ.matrix.form.flip.ker
  exact ⟨{ U := W
           pair := (Pairing.reduce Λ.matrix.form).comp q.toLinearMap
           dual := weightedDual T.after.val ((Symplectic.target T.Ω).onRight Λ.matrix)
           paired := pull_paired (r := T.quotient b Λ) (q := q) (t := T.output)
             bq l.injective l.surjective heq
           conjugation := j.comp q
           dense := hj.comp l.surjective.denseRange j.continuous
           form := pull_unitary (r := T.quotient b Λ) (q := q) (t := T.output)
             (twist_unitary T.after hp') l.injective heq
           bound := pull_bound (r := T.quotient b Λ) (q := q) (t := T.output) bg heq }⟩

end BMSZ.Theory.MixedBound
