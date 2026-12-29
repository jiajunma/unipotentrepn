import CombUnipotent.Theory.GoodGrowthSmooth
import CombUnipotent.Theory.FamilyChart

/-! # A parabolic model with two oscillator actions and one orbit frame per row -/

noncomputable section

namespace BMSZ.Theory.GoodParabolic
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}

/-- Oscillator and orbit data common to all parabolic comparisons on this row. -/
structure Base (D : LocalData) (W : Tensors T) (b : GoodTower.Coordinates C L)
    {d : Components C A} (c : d.ContinuousNeg) (p : Paint (x :: xs))
    (hd : 2 ≤ (L.obj p).sig.dim) where
  U : ClassicalGroup
  R : ClassicalGroup
  Z : FamilyBounds.Weak.Diagrams (L.obj p.tail).toClassicalGroup U R (L.obj p).sig.kind
    (p.program (L.labels p) (L.labels p.tail) hd).orbit (L.obj p.tail).signs
    (picked (p.program (L.labels p) (L.labels p.tail) hd))
  same : Z.S (picked (p.program (L.labels p) (L.labels p.tail) hd)) =
    (L.obj p).toClassicalGroup
  oscillator : W.Realization (b.out p) (b.src p) (place Z.family _ same).Ω
  action : OscillatorAction (L.obj p) (L.obj p.tail) (place Z.family _ same)
  tests : OrbitFrame (L.obj p)
  registered : tests ∈ D.orbitFrames (L.obj p)
  scope : ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    frame (L.labels p) (L.labels p.tail) hd Z.family same Z.tests
      (d.last c (L.labels p) (b.out p)) X action tests ∈ D.adaptedLifts _

structure Chart (D : LocalData) (W : Tensors T) (b : GoodTower.Coordinates C L)
    {d : Components C A} (c : d.ContinuousNeg) (p : Paint (x :: xs))
    (hd : 2 ≤ (L.obj p).sig.dim) (domain : LiftDomain := .all) extends Base D W b c p hd where
  comparison : ∀ X : Smooth (L.obj p.tail), W.Admits C L domain p.tail X →
    ClassicalGroup.Family.ParabolicSeries Z X

variable {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

/-- A parabolic comparison valid for all series includes the fixed tower. -/
def Chart.fixed (m : Chart D W b c p hd) : Chart D W b c p hd .fixed where
  toBase := m.toBase
  comparison X h := m.comparison X h.series

instance : Coe (Chart D W b c p hd) (Chart D W b c p hd .fixed) := ⟨Chart.fixed⟩

end BMSZ.Theory.GoodParabolic
