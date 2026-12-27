import CombUnipotent.Analysis.IntegralCycleFamilyNative
import CombUnipotent.Theory.FamilySummands

/-! # Registered induction from the native Rallis decomposition -/

noncomputable section
namespace BMSZ.Theory
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

open FamilyBounds

/-- Input for a large row. Both principal series occur on actual
smooth spaces for the preceding row and its complex conjugate. -/
structure NativeRow (D : LocalData) {p : Paint (x :: xs)} (s : p.Realizes S)
    (u : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim) {X : Smooth A} (r : Result X) where
  U : ClassicalGroup
  R : ClassicalGroup
  F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind (p.program s u hd).orbit A.signs
  same : F.S (picked (p.program s u hd)) = S.toClassicalGroup
  tests : AmbientTests F
  readings : FixedReadings F
  last : Last p S
  d : Differential (S := S) (place F _ same) (incoming s u hd F) X
  scope : RegisteredRow D (make s u hd F X same d tests last)
  sections : ConjugateSections s u hd F r

def NativeRow.summand {p : Paint (x :: xs)} {s : p.Realizes S} {u : p.tail.Realizes A}
    {hd : 2 ≤ S.sig.dim} {r : Result X} (m : NativeRow D s u hd r)
    (a : A.toClassicalGroup.CoverData) (e : A.cycles = lines a (SquareRoot.orbit p.tail)) :
    Summand D s u hd X where
  U := m.U
  R := m.R
  F := m.F
  same := m.same
  tests := m.tests
  readings := m.readings
  last := m.last
  d := m.d
  scope := m.scope
  principal := FamilyBounds.principal s u hd m.F a e r m.sections

/-- The scalar base and the chosen oscillator in low dimensions stay
independent of the principal-series comparison. -/
structure NativePlan (D : LocalData) (L : Stages) : Prop where
  covers : ∀ {ys : DualPart} (p : Paint ys), (L.obj p).toClassicalGroup.CoverData
  cycles : ∀ {ys : DualPart} (p : Paint ys),
    (L.obj p).cycles = lines (covers p) (SquareRoot.orbit p)
  stages : ∀ {ys : DualPart} (p : Paint ys), background (L.obj p) ∈ D.cycleStages
  scalar : ∀ {ys : DualPart} (p : Paint ys), (L.obj p).sig.dim ≤ 1 →
    Nonempty (ScalarModel D (L.obj p))
  seed : ∀ p : Paint [], ∃ (X : Smooth (L.obj p)) (v : Line X), v.Correct
  small : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys)),
    (L.obj p).sig.dim ≤ 1 → ∀ X : Smooth (L.obj p.tail), Result X →
      ∃ t : Theta (L.obj p) X y, t.Characters p
  large : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys))
    (hd : 2 ≤ (L.obj p).sig.dim) (X : Smooth (L.obj p.tail)) (r : Result X),
      Nonempty (NativeRow D (L.labels p) (L.labels p.tail) hd r)

theorem NativePlan.summands (m : NativePlan D L) : SummandPlan D L where
  covers := m.covers
  cycles := m.cycles
  stages := m.stages
  scalar := m.scalar
  seed := m.seed
  small := m.small
  large p hd X r := by
    obtain ⟨z⟩ := m.large p hd X r.theorem_10_9.1
    exact ⟨z.summand (m.covers p.tail) (m.cycles p.tail)⟩

theorem NativePlan.register (m : NativePlan D L) : RegisteredPlan D L :=
  m.summands.register

end BMSZ.Theory
