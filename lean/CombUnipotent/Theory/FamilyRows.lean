import CombUnipotent.Analysis.IntegralCycleFamilyFixed
import CombUnipotent.Theory.LiftDomain

/-! # Registering the real forms from the actual stabilizer classes -/

noncomputable section
namespace BMSZ.Theory
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

/-- The middle and final readings are fixed by the filtration models.
Both geometric upper bounds will follow from the source. -/
structure FamilyRow (D : LocalData) {p : Paint (x :: xs)} (s : p.Realizes S)
    (u : p.tail.Realizes A) (t : Theta S X x) : Prop where
  characters : t.Characters p
  small : S.sig.dim ≤ 1 → A.linear ∧ S.linear ∧ Nonempty (ScalarModel D S)
  large : ∀ h : 2 ≤ S.sig.dim, RegisteredRow D t ∧ FamilyBounds.FixedRows t (p.program s u h)

theorem FamilyRow.model {p : Paint (x :: xs)} {s : p.Realizes S} {u : p.tail.Realizes A}
    {t : Theta S X x} (row : FamilyRow D s u t) (d : A.toClassicalGroup.CoverData)
    (e : A.cycles = FamilyBounds.lines d (SquareRoot.orbit p.tail))
    (a : S.toClassicalGroup.CoverData) (v : S.cycles = FamilyBounds.lines a (SquareRoot.orbit p))
    (r : Result X) :
    ModelRow D s u t := by
  refine ⟨row.characters,row.small,fun h ↦ ?_⟩
  obtain ⟨ht,hf⟩ := row.large h
  refine ⟨ht,FamilyBounds.real_forms s u d t h e r (FamilyBounds.principal_rows t hf),a,?_⟩
  rwa [SquareRoot.orbit_target s u h]

/-- The choice of the partial cycle theory is made before any representation
is constructed. No upper bound or comparison is a field of a large row. -/
structure FamilyPlan (D : LocalData) (L : Stages) (domain : LiftDomain := .all) : Prop where
  covers : ∀ {ys : DualPart} (p : Paint ys), (L.obj p).toClassicalGroup.CoverData
  cycles : ∀ {ys : DualPart} (p : Paint ys),
    (L.obj p).cycles = FamilyBounds.lines (covers p) (SquareRoot.orbit p)
  stages : ∀ {ys : DualPart} (p : Paint ys), background (L.obj p) ∈ D.cycleStages
  seed : ∀ p : Paint [], ∃ X : Smooth (L.obj p), Nonempty (ScalarModel D (L.obj p)) ∧
    ∃ v : Line X, v.Correct
  step : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys))
    (X : Smooth (L.obj p.tail)), domain.Registered D L p.tail X →
    ∃ t : Theta (L.obj p) X y, FamilyRow D (L.labels p) (L.labels p.tail) t

variable {domain : LiftDomain}

theorem FamilyPlan.register (h : FamilyPlan D L domain) : RegisteredPlan D L where
  stages := h.stages
  seed := h.seed
  step p X r := by
    obtain ⟨t,k⟩ := h.step p X (.of_history r)
    exact ⟨t,k.model (h.covers p.tail) (h.cycles p.tail) (h.covers p) (h.cycles p)
      r.series.theorem_10_9.1⟩

namespace FamilyPlan
variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] (h : FamilyPlan D L domain) {T : Tower} {C : Charts T}

/-- This plan has all the rows needed by the existing packet construction. -/
def model (ht : T.FromPairs) (hc : C.models ⊆ D.cycleStages)
    (c : TowerPlan h.register.plan C) : ConstructionModel D C :=
  ⟨L,h.register,ht,hc,c⟩

end FamilyPlan
end BMSZ.Theory
