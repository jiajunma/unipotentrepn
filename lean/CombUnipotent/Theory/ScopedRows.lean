import CombUnipotent.Howe.CenterAtStage
import CombUnipotent.Howe.SelectedRow
import CombUnipotent.Theory.TowerPlan
import CombUnipotent.Theory.OrbitFrameReading

/-! # From individually scoped classical theorems to the analytic recursion -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer
open scoped ComplexConjugate

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

/-- Origin data in dimension at most one. The category is obtained
from the same primitive-ideal input as at positive rank. -/
structure ScalarModel (D : LocalData) (S : Stage) where
  tests : OrbitFrame S
  registered : tests ∈ D.orbitFrames S
  assigned : ∃ d : S.toClassicalGroup.CoverData, S.cycles = FamilyBounds.lines d tests.orbit
  scalar : ∀ z, S.center.incl z = algebraMap ℂ S.R (S.center.character S.rows z)
  read : ∀ {Y : Smooth S} (v : Line Y), v.Correct →
    S.cycles.has Y.π (originCycle S.sig.kind S.signs)

def ScalarModel.origin [hPrimitive : Fact (LocalData.PrimitiveOn D)] (d : ScalarModel D S)
    (ho : OrbitInput S.rows (root S.sig.kind)) : Origin S :=
  ⟨d.tests.category (hPrimitive.out _ d.registered) ho
    (d.tests.reading d.assigned.choose d.assigned.choose_spec),
    d.scalar,d.read⟩

/-- A row indexed by its history, with the matrix coordinates of each
single group and the two prescribed vacuum lines. -/
def _root_.BMSZ.LocalData.adaptedLifts (D : LocalData) (t : Theta S X x) : Set (RowFrame t) :=
  {r | r ∈ D.fullLifts t ∧ RowCoordinates t}

/-- Registration selects a row and its orbit tests. Central transfer
is proved from the coordinates of the row. -/
def RegisteredRow (D : LocalData) (t : Theta S X x) : Prop :=
  ∃ r : RowFrame t, r ∈ D.adaptedLifts t ∧ r.tests ∈ D.orbitFrames S

theorem RegisteredRow.theory [hPrimitive : Fact (LocalData.PrimitiveOn D)] {t : Theta S X x}
    (h : RegisteredRow D t) (ho : OrbitInput S.rows (root S.sig.kind))
    (w : ∀ u : OrbitFrame S, u.Reads)
    (f : ∀ r : RowFrame t, r.Filtered) (q : RowFrame.Quotients t) : Nonempty t.Theory := by
  obtain ⟨r,hr,hu⟩ := h
  exact ⟨r.theory (hPrimitive.out _ hu) ho (w r.tests)
    (hr.2.transfer r) (f r) q⟩

theorem characterLaw_reset
    [hCharacterAction : Fact (LocalData.CharacterActionOn D)] (h : background S ∈ D.cycleStages) :
    CharacterLaw S := by
  have hc := hCharacterAction.out _ h
  exact ⟨hc.det,hc.grade⟩

/-- For large rows state the geometric upper bounds and doubled
principal series data via the real forms of the actual source. -/
structure ModelRow (D : LocalData) {p : Paint (x :: xs)} (s : p.Realizes S)
    (a : p.tail.Realizes A) (t : Theta S X x) : Prop where
  characters : t.Characters p
  small : S.sig.dim ≤ 1 → A.linear ∧ S.linear ∧ Nonempty (ScalarModel D S)
  large : ∀ hn : 2 ≤ S.sig.dim, RegisteredRow D t ∧ t.RealForms (p.program s a hn) ∧
    ∃ d : S.toClassicalGroup.CoverData, S.cycles = FamilyBounds.lines d (p.program s a hn).orbit

section
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {p : Paint (x :: xs)} {s : p.Realizes S}
  {a : p.tail.Realizes A} {t : Theta S X x} (row : ModelRow D s a t)
  (hn : 2 ≤ S.sig.dim) (hs : background S ∈ D.cycleStages)
  (ha : background A ∈ D.cycleStages) (prev : Series p.tail X)

include row hn hs ha prev

omit hPrimitive in
/-- The preceding row supplies the witness for the real-form comparison.
The cycle reading on its selected full lift supplies the filtration
before applying the induction step at the current row. -/
theorem ModelRow.goodFiltration (r : RowFrame t) : r.Filtered := by
  obtain ⟨_,hp,hx⟩ := prev.verified.1.induction
  obtain ⟨b⟩ := hx.unitary
  have c := row.characters.actions s a hn (characterLaw_reset ha) (characterLaw_reset hs)
  obtain ⟨_,f,d,e⟩ := row.large hn
  obtain ⟨_,⟨m⟩⟩ := t.comparison _ f ⟨b,t.source_data _ b c hp hx⟩
  have h := c.output m.full
  rw [e] at h
  obtain ⟨_,L,g,_⟩ := h.2
  exact ⟨L,g⟩

omit hPrimitive in
theorem ModelRow.finiteTypes : RowFrame.FiniteTypes t := by
  obtain ⟨⟨r,_⟩,_⟩ := row.large hn
  exact (ModelRow.goodFiltration row hn hs ha prev r).finiteTypes

end

theorem ModelRow.data [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] {p : Paint (x :: xs)} {s : p.Realizes S}
    {a : p.tail.Realizes A} {t : Theta S X x} (d : ModelRow D s a t)
    (hs : background S ∈ D.cycleStages) (ha : background A ∈ D.cycleStages)
    (prev : Series p.tail X)
    (assign : ∃ (d : A.toClassicalGroup.CoverData) (ys : DualPart),
      A.cycles = FamilyBounds.lines d ys) : t.RowData s a := by
  refine t.row s a d.characters (fun h ↦ ?_) (fun hn ↦ ?_)
  · obtain ⟨u,v,⟨k⟩⟩ := d.small h
    exact ⟨u,v,⟨k.origin (GoodParameter.stageInput s)⟩⟩
  · obtain ⟨ht,hr,k,e⟩ := d.large hn
    have hw (u : OrbitFrame S) : u.Reads := by
      rw [SquareRoot.orbit_target s a hn,u.paint s] at e
      exact u.reading k e
    obtain ⟨_,hp,r⟩ := prev.verified.1.induction
    obtain ⟨b⟩ := r.unitary
    have c := d.characters.actions s a hn (characterLaw_reset ha) (characterLaw_reset hs)
    obtain ⟨_,U,R,F,_,he,_⟩ := hr ⟨b,t.source_data _ b c hp r⟩
    have hq := Paper.Howe.actual_row s a hn F he assign prev
    exact ⟨characterLaw_reset ha,characterLaw_reset hs,
      ht.theory (GoodParameter.stageInput s) hw
        (ModelRow.goodFiltration d hn hs ha prev) hq,hr⟩

/-- A history all of whose doubled steps have actually been registered. -/
abbrev RegisteredPrefix (D : LocalData) (L : Stages) {xs : DualPart} (p : Paint xs)
    (X : Smooth (L.obj p)) : Prop :=
  L.History (fun t ↦ RegisteredRow D t) p X

/-- This version of the row input requires no separate theorem fields
for Howe, transfer, primitive ideals or admissibility. -/
structure RegisteredPlan (D : LocalData) (L : Stages) : Prop where
  stages : ∀ {ys : DualPart} (p : Paint ys), background (L.obj p) ∈ D.cycleStages
  seed : ∀ p : Paint [], ∃ X : Smooth (L.obj p), Nonempty (ScalarModel D (L.obj p)) ∧
    ∃ v : Line X, v.Correct
  step : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys))
    (X : Smooth (L.obj p.tail)), RegisteredPrefix D L p.tail X →
    ∃ t : Theta (L.obj p) X y, ModelRow D (L.labels p) (L.labels p.tail) t

/-- Data on every series in particular apply on registered prefixes. -/
theorem RegisteredPlan.ofSeries
    (stages : ∀ {ys : DualPart} (p : Paint ys), background (L.obj p) ∈ D.cycleStages)
    (seed : ∀ p : Paint [], ∃ X : Smooth (L.obj p), Nonempty (ScalarModel D (L.obj p)) ∧
      ∃ v : Line X, v.Correct)
    (step : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys)) (X : Smooth (L.obj p.tail)),
      Series p.tail X → ∃ t : Theta (L.obj p) X y, ModelRow D (L.labels p) (L.labels p.tail) t) :
    RegisteredPlan D L :=
  ⟨stages,seed,fun p X h ↦ step p X h.series⟩

namespace Paper.Howe
open FamilyBounds

/-- This identifies the compact cycle assignment of the stage without invoking the
current induction step. A history fixes the previous object when the diagram is nonempty. -/
theorem cycle_assignment {D : LocalData} {L : Stages} (m : RegisteredPlan D L)
    {ys : DualPart} {p : Paint ys} {X : Smooth (L.obj p)}
    (h : RegisteredPrefix D L p X) :
  ∃ (d : (L.obj p).toClassicalGroup.CoverData) (v : DualPart),
        (L.obj p).cycles = lines d v := by
  cases ys with
  | nil =>
    obtain ⟨_, ⟨k⟩, _⟩ := m.seed p
    obtain ⟨d, e⟩ := k.assigned
    exact ⟨d, k.tests.orbit, e⟩
  | cons y rest =>
    unfold RegisteredPrefix at h
    rw [Stages.History] at h
    obtain ⟨_, Y, _, hy, _⟩ := h
    obtain ⟨_, row⟩ := m.step p Y hy
    by_cases hs : (L.obj p).sig.dim ≤ 1
    · obtain ⟨_, _, ⟨k⟩⟩ := row.small hs
      obtain ⟨d, e⟩ := k.assigned
      exact ⟨d, k.tests.orbit, e⟩
    · have hd : 2 ≤ (L.obj p).sig.dim := by omega
      obtain ⟨_, _, d, e⟩ := row.large hd
      exact ⟨d, (p.program (L.labels p) (L.labels p.tail) hd).orbit, e⟩

end Paper.Howe

def RegisteredPlan.plan [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] (h : RegisteredPlan D L) : LiftPlan where
  toStages := L
  seed p := by
    obtain ⟨Y,⟨d⟩,hv⟩ := h.seed p
    exact ⟨Y,⟨d.origin (GoodParameter.stageInput (L.labels p))⟩,hv⟩
  scope t := RegisteredRow D t
  step p Y hy :=
    ⟨(h.step p Y hy).choose,
      (h.step p Y hy).choose_spec.data (h.stages p) (h.stages p.tail) hy.series
        (Paper.Howe.cycle_assignment h hy),
      fun hd ↦ ((h.step p Y hy).choose_spec.large hd).1⟩

end BMSZ.Theory
