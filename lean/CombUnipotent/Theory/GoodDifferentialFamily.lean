import CombUnipotent.Theory.GoodDifferentialRegistration

/-! # A doubled family without a separate derivative on any quotient -/

noncomputable section

namespace BMSZ.Theory.GoodDifferential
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

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}

structure Family (D : LocalData) (W : Tensors T) (b : GoodTower.Coordinates C L)
    {d : Components C A} (c : d.ContinuousNeg) (p : Paint (x :: xs))
    (hd : 2 ≤ (L.obj p).sig.dim) (domain : LiftDomain := .fixed) where
  U : ClassicalGroup
  R : ClassicalGroup
  F : ClassicalGroup.Family (L.obj p.tail).toClassicalGroup U R (L.obj p).sig.kind
    (p.program (L.labels p) (L.labels p.tail) hd).orbit (L.obj p.tail).signs
  same : F.S (picked (p.program (L.labels p) (L.labels p.tail) hd)) =
    (L.obj p).toClassicalGroup
  oscillator : W.Realization (b.out p) (b.src p) (place F _ same).Ω
  tests : AmbientTests F
  readings : FixedReadings F
  scope : ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    Registered (L.labels p) (L.labels p.tail) hd F same tests (d.last c (L.labels p) (b.out p)) X D
  principal : ∀ X : Smooth (L.obj p.tail), W.Admits C L domain p.tail X →
    PrincipalAt (L.labels p) (L.labels p.tail) hd F X

variable {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

namespace Family
variable {domain : LiftDomain}

def doubled (m : Family D W b c p hd domain) : Doubled D W b c p hd domain where
  U := m.U
  R := m.R
  F := m.F
  same := m.same
  oscillator := m.oscillator
  tests := m.tests
  readings := m.readings
  differential X h := ((registered_iff _ _ _ _ _ _ _ _ _).mp (m.scope X h)).choose
  scope X h := ((registered_iff _ _ _ _ _ _ _ _ _).mp (m.scope X h)).choose_spec
  principal := m.principal

def recover (m : Doubled D W b c p hd domain) : Family D W b c p hd domain where
  U := m.U
  R := m.R
  F := m.F
  same := m.same
  oscillator := m.oscillator
  tests := m.tests
  readings := m.readings
  scope X h := (registered_iff _ _ _ _ _ _ _ _ _).mpr ⟨_,m.scope X h⟩
  principal := m.principal

theorem exists_iff :
    Nonempty (Family D W b c p hd domain) ↔ Nonempty (Doubled D W b c p hd domain) :=
  ⟨Nonempty.map doubled,Nonempty.map recover⟩

end Family

end BMSZ.Theory.GoodDifferential
