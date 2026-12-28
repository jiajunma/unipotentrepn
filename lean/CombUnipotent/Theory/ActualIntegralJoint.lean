import CombUnipotent.Theory.ActualIntegralCoherent

/-! # Both cycle formulas with the prescribed metric of each row -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

open Construction Orbit.MYD
open IntegralChange
open _root_.ILS

section
variable {x : ℕ} {xs : DualPart} (M : LiftPlan) (p : Paint (x :: xs))
  (d : CharacterLaw (M.obj p)) (a : (M.obj p).toClassicalGroup.CoverData)
  (ha : (M.obj p).cycles = lines a (SquareRoot.orbit p))
  (e : Fin 2) (he : e.val < twists (x :: xs) p.kind)

include d he in
theorem chain_cycle (I : (M.next p).Integral (chain M p.tail)) :
    (M.obj p).cycles.has
      (IntegralLabel.signed (M.obj p) e ((M.next p).quotient (chain M p.tail) I))
      (ACResult.linearPre e p.cycle) := by
  have h := M.cycle p e he d
  rw [M.recursion] at h
  refine IntegralLabel.on_integral (t := M.next p) ?_ ((M.integral p _).2 I)
  unfold IntegralLabel.signed
  split
  · rename_i h₁
    rw [h₁,FinalTwist.one] at h
    rw [h₁]
    exact h
  rename_i h₀
  have : e = 0 := by omega
  rw [this,FinalTwist.zero] at h
  rw [this]
  exact h

variable {q : Theta (M.obj p) (M.rep p.tail) x}
  {P : Program (M.obj p) (M.obj p.tail)}
  {i : Aligned (M.next p) q (chain M p.tail) (chain M p) P}
  {I : (M.next p).Integral (chain M p.tail)}
  {J : q.Integral (Bar.witness (chain M p.tail))}

include d he ha in
theorem chain_classes (hi : i.Compares I J) :
    FamilyBounds.Realized a (SquareRoot.orbit p)
      (IntegralLabel.signed (M.obj p) e ((M.next p).quotient (chain M p.tail) I))
      (ACResult.linearPre e p.cycle) ∧
    FamilyBounds.Realized a (SquareRoot.orbit p)
      (IntegralLabel.signed (M.obj p) e (q.quotient (Bar.witness (chain M p.tail)) J))
      (ACResult.linearPre e p.cycle) := by
  have h := chain_cycle M p d e he I
  have g := IntegralLabel.on_other (e := e) h hi.quotient
  rw [ha] at h g
  exact ⟨FamilyBounds.realized a h, FamilyBounds.realized a g⟩

end

variable {x : ℕ} {xs : DualPart} (M : LiftPlan) (p : Paint (x :: xs))
  (d : CharacterLaw (M.obj p)) (a : (M.obj p).toClassicalGroup.CoverData)
  (ha : (M.obj p).cycles = lines a (SquareRoot.orbit p))
  (hd : 2 ≤ (M.obj p).sig.dim) {U R : ClassicalGroup}
  (F : (M.obj p.tail).Family U R (M.obj p).sig.kind
    (p.program (M.labels p) (M.labels p.tail) hd).orbit (M.obj p.tail).signs)
  (q : Theta (M.obj p) (M.rep p.tail) x)

variable (i : Aligned (M.next p) q (chain M p.tail) (chain M p)
    (p.program (M.labels p) (M.labels p.tail) hd))

/-- All tests use the conjugate pairing of the metric from the preceding
row. At the selected test, the very same integral is compared to every
presentation of the quotient carrying the next metric. -/
def Joint : Prop :=
  let w := chain M p.tail
  let u := Bar.witness w
  let k₀ := picked (p.program (M.labels p) (M.labels p.tail) hd)
  Prepared (M.labels p) (M.labels p.tail) hd F q w ∧
  (∀ k, ∀ Z : (F.d k).Integrals (F.γ k) (M.rep p.tail).π u.pair (M.obj p.tail).order,
    FamilyBounds.Classes F k Z (M.obj p.tail).cycle) ∧
  ∀ Z : (F.d k₀).Integrals (F.γ k₀) (M.rep p.tail).π u.pair (M.obj p.tail).order,
    ∃ J : q.Integral u,
      HEq J.matrix (Z.I.source.step 1) ∧
      HEq ((Symplectic.target q.Ω).onQuotient J.matrix)
        (FamilyBounds.intermediate (F.d k₀) Z) ∧
      ∀ I : (M.next p).Integral w, i.Compares I J ∧
        ∀ e : Fin 2, e.val < twists (x :: xs) p.kind →
          FamilyBounds.Realized a (SquareRoot.orbit p)
            (IntegralLabel.signed (M.obj p) e ((M.next p).quotient w I))
            (ACResult.linearPre e p.cycle) ∧
          FamilyBounds.Realized a (SquareRoot.orbit p)
            (IntegralLabel.signed (M.obj p) e (q.quotient u J))
            (ACResult.linearPre e p.cycle)

include d ha in
theorem joint (hr : FixedReadings F)
    (h : Prepared (M.labels p) (M.labels p.tail) hd F q (chain M p.tail)) :
    Joint M p a hd F q i := by
  let P := p.program (M.labels p) (M.labels p.tail) hd
  refine ⟨h,fun k Z ↦ FamilyBounds.classes F k Z P.setup hr h.readings.outputs,?_⟩
  intro Z
  obtain ⟨J,hJ,hq⟩ := IntegralLabel.selected_matrix q (Bar.witness (chain M p.tail))
    P F h.selected Z
  refine ⟨J,hJ,hq,fun I ↦ ?_⟩
  have hc := i.compares I J h.exists_integral
  exact ⟨hc,fun e he ↦ chain_classes M p d a ha e he hc⟩

end BMSZ.Theory.GoodIntegral
