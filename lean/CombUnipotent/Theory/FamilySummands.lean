import CombUnipotent.Analysis.IntegralCycleFamilyParameters
import CombUnipotent.Theory.FamilyRows

/-! # The rows chosen directly from the real-form family -/

noncomputable section
namespace BMSZ.Theory
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

open FamilyBounds

theorem Stages.predecessor (L : Stages) (p : Paint xs) : Predecessor (L.obj p) := by
  cases xs with
  | nil =>
    intro y ys h
    rw [(L.labels p).rows] at h
    contradiction
  | cons => exact ((L.labels p).successor (L.labels p.tail)).predecessor

/-- A large row from the doubled family. The oscillator, the input twist,
and its two strict margins are determined by this presentation. -/
structure Summand (D : LocalData) {p : Paint (x :: xs)} (s : p.Realizes S)
    (u : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim) (X : Smooth A) where
  U : ClassicalGroup
  R : ClassicalGroup
  F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind (p.program s u hd).orbit A.signs
  same : F.S (picked (p.program s u hd)) = S.toClassicalGroup
  tests : AmbientTests F
  readings : FixedReadings F
  last : Last p S
  d : Differential (S := S) (place F _ same) (incoming s u hd F) X
  scope : RegisteredRow D (make s u hd F X same d tests last)
  principal : PrincipalAt s u hd F X

theorem Summand.row {p : Paint (x :: xs)} {s : p.Realizes S} {u : p.tail.Realizes A}
    {hd : 2 ≤ S.sig.dim} (m : Summand D s u hd X) (a : S.toClassicalGroup.CoverData)
    (r : S.cycles = lines a (SquareRoot.orbit p)) (hp : Predecessor A) :
    ∃ t : Theta S X x, FamilyRow D s u t := by
  refine ⟨_,make_characters s u hd m.F m.last X m.tests m.same m.d,
    fun h ↦ False.elim (by omega),fun _ ↦ ⟨m.scope,?_⟩⟩
  exact fixed_rows s u hd m.F m.same a r m.tests m.readings hp m.principal m.last m.d

/-- The only small-row inputs beyond the scalar model are the
oscillator and character choices in (3.16). -/
structure SummandPlan (D : LocalData) (L : Stages) (domain : LiftDomain := .all) : Prop where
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
    (hd : 2 ≤ (L.obj p).sig.dim) (X : Smooth (L.obj p.tail)), domain.Registered D L p.tail X →
      Nonempty (Summand D (L.labels p) (L.labels p.tail) hd X)

variable {domain : LiftDomain}

theorem SummandPlan.family (m : SummandPlan D L domain) : FamilyPlan D L domain where
  covers := m.covers
  cycles := m.cycles
  stages := m.stages
  seed p := by
    obtain ⟨X,v,hv⟩ := m.seed p
    exact ⟨X,m.scalar p (Stage.empty_size (L.labels p).rows),v,hv⟩
  step p X r := by
    by_cases h : (L.obj p).sig.dim ≤ 1
    · obtain ⟨t,ht⟩ := m.small p h X r.series.theorem_10_9.1
      exact ⟨t,ht,fun _ ↦ ⟨(m.covers p.tail).linear,(m.covers p).linear,m.scalar p h⟩,
        fun _ ↦ False.elim (by omega)⟩
    obtain ⟨j⟩ := m.large p (by omega) X r
    exact j.row (m.covers p) (m.cycles p) (L.predecessor p.tail)

theorem SummandPlan.register (m : SummandPlan D L domain) : RegisteredPlan D L :=
  m.family.register

end BMSZ.Theory
