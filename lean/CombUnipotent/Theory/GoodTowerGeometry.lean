import CombUnipotent.Theory.GoodTowerSummands

/-! # The construction from form coordinates and doubled families -/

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
  {b : Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}

/-- The remaining geometric and classical data. These specify the
covers, the square-root readings and the full doubled families. -/
structure Families (D : LocalData) (W : Tensors T) (b : Coordinates C L)
    {d : Components C A} (c : d.ContinuousNeg) : Prop where
  covers : ∀ {ys : DualPart} (p : Paint ys), (L.obj p).toClassicalGroup.CoverData
  cycles : ∀ {ys : DualPart} (p : Paint ys),
    (L.obj p).cycles = lines (covers p) (SquareRoot.orbit p)
  scalar : ∀ {ys : DualPart} (p : Paint ys), (L.obj p).sig.dim ≤ 1 →
    Nonempty (ScalarModel D (L.obj p))
  seed : ∀ p : Paint [], ∃ (X : Smooth (L.obj p)) (v : Line X), v.Correct
  small : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys)),
    (L.obj p).sig.dim ≤ 1 → ∀ X : Smooth (L.obj p.tail), Result X →
      Nonempty (Theta (L.obj p) X y)
  large : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys)) (hd : 2 ≤ (L.obj p).sig.dim),
    Nonempty (Doubled D W b c p hd)

namespace Families

variable (m : Families D W b c) (hc : C.models ⊆ D.cycleStages)
include m hc

theorem summands : SummandPlan (W.bind C D) L .fixed where
  covers := m.covers
  cycles := m.cycles
  stages p := hc (b.models p)
  scalar p h := by
    obtain ⟨t⟩ := m.scalar p h
    exact ⟨⟨t.tests,t.registered,t.assigned,t.scalar,t.read⟩⟩
  seed := m.seed
  small p h X r := by
    obtain ⟨t⟩ := m.small p h X r
    exact ⟨t,small_signs (L.labels p) t (m.covers p).linear (m.covers p.tail).linear h⟩
  large p h X r := ⟨(m.large p h).some.summand X (Tensors.admits r)⟩

variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] (ht : T.FromPairs) (l : Lines A C) (h : W.ZeroSpace C)

def model : ConstructionModel (W.bind C D) C :=
  let r := (m.summands hc).register
  construction r (b.forms r) d l h ht hc

end Families

end BMSZ.Theory.GoodTower
