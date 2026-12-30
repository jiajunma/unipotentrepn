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
def wallList : LocalData where
  packets := {w.evaluation.packet}
  restrictions := w.evaluation.indexTwo

def onWall : Catalog (wallList b hAtlas k w) M :=
  change b (E := wallList b hAtlas k w)

theorem packets_eq :
    (wallList b hAtlas k w).packets = {w.evaluation.packet} := rfl

theorem restrictions_eq :
    (wallList b hAtlas k w).restrictions = w.evaluation.indexTwo := rfl

/-- The remaining inputs for this wall are three assertions on one
connected problem and the restriction theorem in the index two case. -/
def WallTheorems : Prop :=
  let P := w.evaluation.packet
  P.RegularCharacters ∧ P.FamilyOrder ∧ P.GeometricCut ∧
    ∀ R ∈ w.evaluation.indexTwo, R.CliffordTheory

theorem wall_iff :
    LocalAssumptions (core (wallList b hAtlas k w)) ↔ WallTheorems b hAtlas k w := by
  constructor
  · intro v
    have hp : w.evaluation.packet ∈ (core (wallList b hAtlas k w)).packets := rfl
    exact ⟨v.regularCharacters _ hp,v.familyOrder _ hp,v.geometricCut _ hp,v.clifford⟩
  intro u
  refine {vacant with clifford := ?_,regularCharacters := ?_,familyOrder := ?_,geometricCut := ?_}
  · exact u.2.2.2
  · intro P hp
    change P = w.evaluation.packet at hp
    subst P
    exact u.1
  · intro P hp
    change P = w.evaluation.packet at hp
    subst P
    exact u.2.1
  · intro P hp
    change P = w.evaluation.packet at hp
    subst P
    exact u.2.2.1

theorem at_wall :
    (forms (onWall b hAtlas k w)).Wall (registered (onWall b hAtlas k w) hAtlas) k :=
  ⟨w.cut,w.geometry,w.evaluation.problems (core (wallList b hAtlas k w)) rfl
    (fun _ hr ↦ hr)⟩

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
