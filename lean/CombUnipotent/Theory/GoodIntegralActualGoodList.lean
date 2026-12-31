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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (k : Parameter) (w : WallAt b hAtlas k)

/-- Add one evaluation and, precisely in the disconnected case, a
single Clifford datum. There are no general induction hypotheses. -/
def wallList : LocalData :=
  { packets := {w.evaluation.packet}
    restrictions := w.evaluation.indexTwo }

def onWall : Catalog (wallList b hAtlas k w) M :=
  change b (wallList b hAtlas k w)

theorem packets_eq :
    (wallList b hAtlas k w).packets = {w.evaluation.packet} := rfl

theorem restrictions_eq :
    (wallList b hAtlas k w).restrictions = w.evaluation.indexTwo := rfl

/-- The new classical inputs at the wall consist of three results
on the specified connected problem and the restriction theorem. -/
def WallTheorems : Prop :=
  let P := w.evaluation.packet
  P.RegularCharacters ∧ P.FamilyOrder ∧ P.GeometricCut ∧
    ∀ R ∈ w.evaluation.indexTwo, R.CliffordTheory

theorem wall_iff :
    LocalData.RegularCharactersOn (wallList b hAtlas k w) ∧
    LocalData.FamilyOrderOn (wallList b hAtlas k w) ∧
    LocalData.GeometricCutOn (wallList b hAtlas k w) ∧
    LocalData.CliffordOn (wallList b hAtlas k w) ↔ WallTheorems b hAtlas k w := by
  constructor
  · exact fun v ↦ ⟨v.1 _ rfl, v.2.1 _ rfl, v.2.2.1 _ rfl, v.2.2.2⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨fun _ e ↦ (show _ = w.evaluation.packet from e).symm ▸ a,
         fun _ e ↦ (show _ = w.evaluation.packet from e).symm ▸ b,
         fun _ e ↦ (show _ = w.evaluation.packet from e).symm ▸ c, d⟩

theorem at_wall :
    (forms (onWall b hAtlas k w)).Wall (registered (onWall b hAtlas k w) hAtlas) k := by
  exact ⟨w.cut,w.geometry,w.evaluation.problems (core (wallList b hAtlas k w)) rfl
    (fun _ hr ↦ hr)⟩

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
