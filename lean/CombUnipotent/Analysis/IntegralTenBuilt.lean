import CombUnipotent.Analysis.IntegralTenSource

/-! # Induction for all ordinary and quaternionic extended paintings -/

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
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}


/-- The successive representations of a painted diagram. Every descent
is computed by the same function and every equality of cycles is a conclusion. -/
inductive Built : {xs : DualPart} → Paint xs → {S : Stage} → Smooth S → Prop where
  | start {xs : DualPart} {p : Paint xs} {A : Stage} {X : Smooth A}
      (a : p.Realizes A) (B : Initial X) : Built p X
  | step {xs : DualPart} {x : ℕ} {p : Paint (x :: xs)} {S A : Stage} {X : Smooth A}
      (s : p.Realizes S) (a : p.tail.Realizes A) (hn : 2 ≤ S.sig.dim)
      (T : Theta S X x) (d : T.Theory) (c : T.Twists (p.program s a hn))
      (k : T.ComparisonData (p.program s a hn)) (previous : Built p.tail X) :
      Built p T.rep

namespace Built
variable {xs : DualPart} {p : Paint xs} {Y : Smooth S}

theorem unique (h : Built p Y) (r : Result Y) : UniqueMetric Y := by
  cases h with
  | start _ B => exact B.line.unique
  | step _ _ _ _ d => exact d.unique r

theorem induction (h : Built p Y) : p.Realizes S ∧ Predecessor S ∧ Result Y := by
  induction h with
  | start a B => exact ⟨a,small_predecessor B.size,B.result⟩
  | step s a hn T d c k prev ih =>
    exact ⟨s,T.descent.predecessor,(T.comparison_step _ d c k ih.2.1 ih.2.2 (prev.unique ih.2.2)).1⟩

theorem theorem_10_9 (h : Built p Y) :
    Result Y ∧ S.cycles.has Y.π p.cycle ∧ p.cycle ≠ 0 := by
  obtain ⟨a,_,r⟩ := h.induction
  rw [← a.cycle]
  exact ⟨r,r.cycle,r.visible⟩

theorem theorem_5_1 (h : Built p Y) :
    Nontrivial Y.E ∧ Positive.Irreducible (fun g ↦ (Y.π g).toLinearMap) ∧
    (∃ B : Form Y.E, UnitaryForm (fun g ↦ Y.π g) B) ∧
    Genuine S.native.defining Y.π ∧ annihilator Y.d = S.ideal ∧
    S.cycles.has Y.π p.cycle ∧ p.cycle ≠ 0 := by
  obtain ⟨r,hv⟩ := h.theorem_10_9
  obtain ⟨b⟩ := r.unitary
  exact ⟨r.nonzero,r.simple,⟨_,b.form⟩,r.genuine,r.annihilator_eq,hv⟩

theorem identifies {p : Paint (x :: xs)} (s : p.Realizes S) (a : p.tail.Realizes A)
    (hn : 2 ≤ S.sig.dim) (T : Theta S X x) (d : T.Theory)
    (c : T.Twists (p.program s a hn)) (k : T.ComparisonData (p.program s a hn))
    (previous : Built p.tail X) (b : Witness X) (I : T.Integral b) :
    T.Identifies I := by
  obtain ⟨_,hp,r⟩ := previous.induction
  exact (T.comparison_step _ d c k hp r (previous.unique r)).2 b I

end Built

end InductionStep

end BMSZ.Analysis.SectionTen
