import CombUnipotent.Theory.GoodIntegralActualGoodWall

/-! # A single evaluation for the actual group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (k : Parameter) (w : WallAt b hAtlas k)

/-- Add one evaluation and, precisely in the disconnected case, a
single Clifford datum. There are no general induction hypotheses. -/
def wallList : LocalData :=
  { basic b with
    packets := {p | ∃ a : LocalAssumptions (core (basic b)), p = (@w a).evaluation.packet}
    restrictions := {r | ∃ a : LocalAssumptions (core (basic b)),
      r ∈ (@w a).evaluation.indexTwo} }

def onWall : Catalog (wallList b hAtlas k w) M :=
  change b (E := wallList b hAtlas k w) (fun s z v ↦ AlgebraAt.group s z v)

theorem forget_wall (z : LocalAssumptions (core (wallList b hAtlas k w))) :
    LocalAssumptions (core (basic b)) where
  __ := z
  clifford := vacant.clifford
  regularCharacters := vacant.regularCharacters
  familyOrder := vacant.familyOrder
  geometricCut := vacant.geometricCut

theorem packets_eq [a : LocalAssumptions (core (basic b))] :
    (wallList b hAtlas k w).packets = {w.evaluation.packet} := by
  ext p
  exact ⟨fun ⟨_,e⟩ ↦ e,fun e ↦ ⟨a,e⟩⟩

theorem restrictions_eq [a : LocalAssumptions (core (basic b))] :
    (wallList b hAtlas k w).restrictions = w.evaluation.indexTwo := by
  ext r
  exact ⟨fun ⟨_,e⟩ ↦ e,fun e ↦ ⟨a,e⟩⟩

variable [a : LocalAssumptions (core (wallList b hAtlas k w))]

/-- The new classical inputs at the wall consist of three results
on the specified connected problem and the restriction theorem. -/
def WallTheorems [LocalAssumptions (core (basic b))] : Prop :=
  let P := w.evaluation.packet
  P.RegularCharacters ∧ P.FamilyOrder ∧ P.GeometricCut ∧
    ∀ R ∈ w.evaluation.indexTwo, R.CliffordTheory

omit a in
theorem wall_iff :
    LocalAssumptions (core (wallList b hAtlas k w)) ↔
      ∃ a : LocalAssumptions (core (basic b)), letI := a; WallTheorems b hAtlas k w := by
  constructor
  · intro v
    let z := forget_wall b hAtlas k w v
    have hp : w.evaluation.packet ∈ (core (wallList b hAtlas k w)).packets := ⟨z,rfl⟩
    exact ⟨z,v.regularCharacters _ hp,v.familyOrder _ hp,v.geometricCut _ hp,
      fun R hR ↦ v.clifford R ⟨z,hR⟩⟩
  rintro ⟨z,u⟩
  let _ := z
  refine {z with clifford := ?_,regularCharacters := ?_,familyOrder := ?_,geometricCut := ?_}
  · rintro R ⟨_,hR⟩
    exact u.2.2.2 R hR
  · rintro _ ⟨_,rfl⟩
    exact u.1
  · rintro _ ⟨_,rfl⟩
    exact u.2.1
  · rintro _ ⟨_,rfl⟩
    exact u.2.2.1

theorem at_wall :
    (forms (onWall b hAtlas k w)).Wall (registered (onWall b hAtlas k w) hAtlas) k := by
  let z := forget_wall b hAtlas k w a
  exact ⟨w.cut,w.geometry,w.evaluation.problems (core (wallList b hAtlas k w)) ⟨z,rfl⟩
    (fun _ hr ↦ ⟨z,hr⟩)⟩

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
