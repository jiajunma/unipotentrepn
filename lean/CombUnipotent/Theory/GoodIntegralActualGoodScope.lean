import CombUnipotent.Theory.GoodIntegralActualGoodList

/-! # No extra induction, comparison or counting inputs for the good packet -/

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

/-- For the original group list only the enveloping algebra assertion remains. -/
theorem basic_iff :
    LocalAssumptions (core (basic b)) ↔ (∀ s z v, TypeAPacket.Duflo (b s z v).R) := by
  constructor
  · exact fun a s z v ↦ a.duflo _ (AlgebraAt.group s z v)
  intro u
  refine {vacant with duflo := ?_}
  intro R _ _ hR
  cases hR with
  | group s z v => exact u s z v

variable (k : Parameter) (w : WallAt b hAtlas k)

/-- Restriction to the one wall preserves the group and Lie model. -/
def differential (t : LieModels b) : LieModels (onWall b hAtlas k w) :=
  fun s z v ↦ {t s z v with iso := (t s z v).iso}

theorem weak (h : ∀ s z v, WeakCategory (b s z v)) :
    ∀ s z v, WeakCategory (onWall b hAtlas k w s z v) := by
  intro s z v
  obtain ⟨a,c,e,f,g,l,u⟩ := h s z v
  exact ⟨a,c,e,f,g,l,u⟩

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

abbrev Cycles := CycleDataAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h)

variable (c : Cycles b hAtlas k w t h)

def inputs := combinedList (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c

theorem domains :
    (inputs b hAtlas k w t h c).siegel = ∅ ∧
    (inputs b hAtlas k w t h c).parabolics = ∅ ∧
    (∀ S, (inputs b hAtlas k w t h c).inductionFrames S = ∅) ∧
    (inputs b hAtlas k w t h c).packets = (wallList b hAtlas k w).packets ∧
    (inputs b hAtlas k w t h c).restrictions = (wallList b hAtlas k w).restrictions :=
  ⟨rfl,rfl,fun _ ↦ rfl,rfl,rfl⟩

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
