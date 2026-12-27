import CombUnipotent.Theory.TowerPlan

/-! # From individually scoped classical theorems to the analytic recursion -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

/-- Origin data in dimension at most one. The category is obtained
from the same primitive-ideal input as at positive rank. -/
structure ScalarModel (D : LocalData) (S : Stage) where
  tests : OrbitFrame S
  registered : tests ∈ D.orbitFrames S
  scalar : ∀ z, S.center.incl z = algebraMap ℂ S.R (S.center.character S.rows z)
  read : ∀ {Y : Smooth S} (v : Line Y), v.Correct →
    S.cycles.has Y.π (originCycle S.sig.kind S.signs)

def ScalarModel.origin [LocalAssumptions D] (d : ScalarModel D S) : Origin S :=
  ⟨d.tests.scopedCategory d.registered,d.scalar,d.read⟩

/-- Only a choice of a model and membership of its two parts in the
respective scopes. In particular no claim of simplicity of the full
lift or of its top cycle occurs here. -/
def RegisteredRow (D : LocalData) (t : Theta S X x) : Prop :=
  ∃ r : RowFrame t, r ∈ D.fullLifts t ∧ r.tests ∈ D.orbitFrames S

theorem RegisteredRow.theory [LocalAssumptions D] {t : Theta S X x}
    (h : RegisteredRow D t) : Nonempty t.Theory := by
  obtain ⟨r,hr,hu⟩ := h
  exact ⟨r.scopedTheory hr hu⟩

theorem characterLaw_reset [LocalAssumptions D] (h : background S ∈ D.cycleStages) :
    CharacterLaw S := by
  have hc := characterLaw h
  exact ⟨hc.det,hc.grade⟩

/-- For large rows state the geometric upper bounds and doubled
principal series data via the real forms of the actual source. -/
structure ModelRow (D : LocalData) {p : Paint (x :: xs)} (s : p.Realizes S)
    (a : p.tail.Realizes A) (t : Theta S X x) : Prop where
  characters : t.Characters p
  small : S.sig.dim ≤ 1 → A.linear ∧ S.linear ∧ Nonempty (ScalarModel D S)
  large : ∀ hn : 2 ≤ S.sig.dim, RegisteredRow D t ∧ t.RealForms (p.program s a hn)

theorem ModelRow.data [LocalAssumptions D] {p : Paint (x :: xs)} {s : p.Realizes S}
    {a : p.tail.Realizes A} {t : Theta S X x} (d : ModelRow D s a t)
    (hs : background S ∈ D.cycleStages) (ha : background A ∈ D.cycleStages) :
    t.RowData s a := by
  refine t.row s a d.characters (fun h ↦ ?_) (fun hn ↦ ?_)
  · obtain ⟨u,v,⟨k⟩⟩ := d.small h
    exact ⟨u,v,⟨k.origin⟩⟩
  · obtain ⟨ht,hr⟩ := d.large hn
    exact ⟨characterLaw_reset ha,characterLaw_reset hs,ht.theory,hr⟩

/-- This version of the row input requires no separate theorem fields
for Howe, transfer, primitive ideals or admissibility. -/
structure RegisteredPlan (D : LocalData) (L : Stages) : Prop where
  stages : ∀ {ys : DualPart} (p : Paint ys), background (L.obj p) ∈ D.cycleStages
  seed : ∀ p : Paint [], ∃ X : Smooth (L.obj p), Nonempty (ScalarModel D (L.obj p)) ∧
    ∃ v : Line X, v.Correct
  step : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys))
    (X : Smooth (L.obj p.tail)), Series p.tail X →
    ∃ t : Theta (L.obj p) X y, ModelRow D (L.labels p) (L.labels p.tail) t

def RegisteredPlan.plan [LocalAssumptions D] (h : RegisteredPlan D L) : LiftPlan where
  toStages := L
  seed p := by
    obtain ⟨Y,⟨d⟩,hv⟩ := h.seed p
    exact ⟨Y,⟨d.origin⟩,hv⟩
  step p Y hy :=
    ⟨(h.step p Y hy).choose,
      (h.step p Y hy).choose_spec.data (h.stages p) (h.stages p.tail)⟩

end BMSZ.Theory
