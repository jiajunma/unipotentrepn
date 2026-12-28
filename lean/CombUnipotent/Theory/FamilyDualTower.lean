import CombUnipotent.Theory.GoodTowerSummands
import CombUnipotent.Theory.FamilyDual

/-! # The fixed doubled family from principal series on the actual row -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
variable {b : Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

variable {U R : ClassicalGroup}
  (Z : FamilyBounds.Weak.Diagrams (L.obj p.tail).toClassicalGroup U R (L.obj p).sig.kind
    (p.program (L.labels p) (L.labels p.tail) hd).orbit (L.obj p.tail).signs
    (picked (p.program (L.labels p) (L.labels p.tail) hd)))
  (same : Z.family.S (picked (p.program (L.labels p) (L.labels p.tail) hd)) =
    (L.obj p).toClassicalGroup)
  (oscillator : W.Realization (b.out p) (b.src p) (place Z.family _ same).Ω)
  (differential : ∀ X : Smooth (L.obj p.tail), Result X →
    Differential (S := L.obj p) (place Z.family _ same)
      (incoming (L.labels p) (L.labels p.tail) hd Z.family) X)
  (scope : ∀ (X : Smooth (L.obj p.tail)) (r : Result X),
    RegisteredRow D (make (L.labels p) (L.labels p.tail) hd Z.family X same (differential X r)
      Z.tests (d.last c (L.labels p) (b.out p))))
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hexp : Bar.Exponentials (L.obj p.tail))
  (hc : ∀ X : Smooth (L.obj p.tail), Result X → ∃ w : Witness X, Bar.Sobolev w)
  (hz : ∀ X : Smooth (L.obj p.tail), Result X → ClassicalGroup.Family.RowSeries Z X)

set_option maxHeartbeats 1000000 in
/-- Fix the family and oscillator first. The only representation on
which the section and compact topology inputs are tested is the source
of the current step. -/
def Doubled.of_series : Doubled D W b c p hd .all where
  U := U
  R := R
  F := Z.family
  same := same
  oscillator := oscillator
  tests := Z.tests
  readings := Z.readings
  differential X r := differential X r.theorem_10_9.1
  scope X r := scope X r.theorem_10_9.1
  principal X r := FamilyBounds.principal _ _ _ Z.family a e r.theorem_10_9.1
    (series_sections (L.labels p) (L.labels p.tail) hd Z a e r.theorem_10_9.1 hexp
      (hc X r.theorem_10_9.1) (hz X r.theorem_10_9.1))

end BMSZ.Theory.GoodTower
