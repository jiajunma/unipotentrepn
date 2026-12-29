import CombUnipotent.Howe.VacuumEquiv

/-!
# Degree zero in the native Howe relation

Keep the precise distinction between finite projections and general
projections in the smooth category. The comparison of multiplicities
uses only continuity, with no assumption on projections.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic Heisenberg
open BMSZ.Analysis.SectionTen.Moment VacuumCriterion
attribute [local instance] dk_compact dk_count dk_open dk_finite dk_right dk_left

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}

variable {X U : Action A.G} {Y Z : Action S.G}

def smoothJoint (b : P.howePair.Joint X Y) : P.smoothPair.Joint X Y :=
  ⟨b.B,b.continuous,b.equivariant⟩

theorem vacuum_related (r : P.howePair.Related X Y) :
    P.HasVacuumType (operators X) ↔
      ∃ y : Y.V, y ≠ 0 ∧ ∀ k : S.native.K, Y.act k.val y = P.targetCharacter k • y := by
  obtain ⟨hx,sx,hy,sy,b,hb⟩ := r
  change CasselmanWallach P.target (operators Y) at hy
  exact vacuum_iff (smoothJoint b) hx sx hy.toSmoothModerate hb sy

variable (m : P.HasVacuumType (operators X))

include m

theorem HasVacuumType.howe_multiplicity (hx : X ∈ P.howePair.source.cw) (sx : X.Simple)
    (hy : Y ∈ P.howePair.target.cw) (sy : Y.Simple)
    (b a : P.howePair.Joint X Y) (hb : b.Nonzero) :
    ∃ c : ℂ, ∀ x w, a.B x w = c • b.B x w := by
  change CasselmanWallach P.target (operators Y) at hy
  exact m.multiplicity hx sx hy.toSmoothModerate sy (smoothJoint b) (smoothJoint a) hb

theorem HasVacuumType.related_targets
    (r : P.howePair.Related X Y) (r' : P.howePair.Related X Z) : Nonempty (Relation Y Z) := by
  obtain ⟨hx,sx,hy,_,b,hb⟩ := r
  obtain ⟨_,_,hz,_,a,ha⟩ := r'
  change CasselmanWallach P.target (operators Y) at hy
  change CasselmanWallach P.target (operators Z) at hz
  obtain ⟨R,_⟩ := m.targets hx sx hy.toSmoothModerate hz.toSmoothModerate
    (smoothJoint b) (smoothJoint a) hb ha
  exact ⟨R⟩

theorem HasVacuumType.related_sources
    (r : P.howePair.Related X Y) (r' : P.howePair.Related U Y) : Nonempty (Relation X U) := by
  obtain ⟨hx,sx,hy,sy,b,hb⟩ := r
  obtain ⟨hu,_,_,_,a,ha⟩ := r'
  change CasselmanWallach P.target (operators Y) at hy
  obtain ⟨R,_⟩ := m.sources hx sx hu hy.toSmoothModerate sy (smoothJoint b) (smoothJoint a) hb ha
  exact ⟨R⟩

theorem HasVacuumType.howe_target
    (r : P.howePair.Related X Y) (r' : P.howePair.Related X Z)
    (t : P.howePair.target.StrictProjections) : Isomorphic Y Z := by
  obtain ⟨R⟩ := m.related_targets r r'
  exact R.isomorphic t r.2.2.1 r'.2.2.1 r.2.2.2.1 r'.2.2.2.1

theorem HasVacuumType.howe_source
    (r : P.howePair.Related X Y) (r' : P.howePair.Related U Y)
    (s : P.howePair.source.StrictProjections) : Isomorphic X U := by
  obtain ⟨R⟩ := m.related_sources r r'
  exact R.isomorphic s r.1 r'.1 r.2.1 r'.2.1

theorem HasVacuumType.howe_finite_target [FiniteDimensional ℂ Y.V]
    (r : P.howePair.Related X Y) (r' : P.howePair.Related X Z) : Isomorphic Y Z := by
  obtain ⟨R⟩ := m.related_targets r r'
  obtain ⟨e,he,_⟩ := R.isomorphic_finite r.2.2.2.1 r'.2.2.2.1
  exact ⟨e,he⟩

theorem HasVacuumType.howe_finite_source [FiniteDimensional ℂ X.V]
    (r : P.howePair.Related X Y) (r' : P.howePair.Related U Y) : Isomorphic X U := by
  obtain ⟨R⟩ := m.related_sources r r'
  obtain ⟨e,he,_⟩ := R.isomorphic_finite r.2.1 r'.2.1
  exact ⟨e,he⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
