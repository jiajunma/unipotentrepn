import CombUnipotent.Theory.GoodTowerEarlier

/-! # Choosing the real-form family before the source representation -/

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

structure Coordinates (C : Charts T) (L : Stages) : Prop where
  models : ∀ {ys : DualPart} (p : Paint ys), background (L.obj p) ∈ C.models
  pairs : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys)),
    T.pair p.kind p.sign p.tail.sign

namespace Coordinates
variable (b : Coordinates C L)
include b

theorem out (p : Paint xs) : Position C (L.obj p) p.kind p.sign :=
  ⟨b.models p,(L.labels p).kind,(L.labels p).sign⟩

theorem src (p : Paint (x :: xs)) : Position C (L.obj p.tail) p.kind.dual p.tail.sign :=
  ⟨b.models p.tail,((L.labels p.tail).kind).trans p.dual,(L.labels p.tail).sign⟩

theorem forms [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] (r : RegisteredPlan D L) : TowerForms r.plan C :=
  ⟨b.models,b.pairs⟩

end Coordinates

/-- One doubled family at a fixed row. In particular the group, oscillator,
tests and cycle readings are chosen before a source or invariant form. -/
structure Doubled (D : LocalData) (W : Tensors T) (b : Coordinates C L)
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
  differential : ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    Differential (S := L.obj p) (place F _ same) (incoming (L.labels p) (L.labels p.tail) hd F) X
  scope : ∀ (X : Smooth (L.obj p.tail)) (r : Series p.tail X),
    RegisteredRow D (make (L.labels p) (L.labels p.tail) hd F X same (differential X r) tests
      (d.last c (L.labels p) (b.out p)))
  principal : ∀ X : Smooth (L.obj p.tail), W.Admits C L domain p.tail X →
    PrincipalAt (L.labels p) (L.labels p.tail) hd F X

variable {b : Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

variable {domain : LiftDomain}

/-- A comparison on all series can always be used on the actual history. -/
def Doubled.fixed (m : Doubled D W b c p hd .all) : Doubled D W b c p hd :=
  {m with principal := fun X h ↦ m.principal X h.series}

def Doubled.summand (m : Doubled D W b c p hd domain) (X : Smooth (L.obj p.tail))
    (r : W.Admits C L domain p.tail X) :
    Summand (W.bind C D) (L.labels p) (L.labels p.tail) hd X where
  U := m.U
  R := m.R
  F := m.F
  same := m.same
  tests := m.tests
  readings := m.readings
  last := d.last c (L.labels p) (b.out p)
  d := m.differential X r.series
  scope := Tensors.bound_iff.mpr ⟨m.scope X r.series,Tensors.assigned _ _ m.oscillator⟩
  principal := m.principal X r

/-- The strict margins at the actual exponents discharge the condition of
the principal-series input, giving a single witness for this family. -/
theorem Doubled.principal_data (m : Doubled D W b c p hd domain)
    (X : Smooth (L.obj p.tail)) (r : W.Admits C L domain p.tail X) :
    ∃ w : Witness X, m.F.PrincipalData X.π w.pair (L.obj p.tail).cycle :=
  m.principal X r (FamilyBounds.margins _ _ _ m.F (L.predecessor p.tail)).2

end BMSZ.Theory.GoodTower
