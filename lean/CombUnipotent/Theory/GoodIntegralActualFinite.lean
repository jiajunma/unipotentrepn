import CombUnipotent.Theory.GoodIntegralActualMatched

/-! # The matched character tests on the same underlying pair domain -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

/-- The comparison only replaces expansion data by matched limits. The scalar
tests are proved directly on the flags, without enlarging the pair domain. -/
def finiteList (E : LocalData) : LocalData :=
  { E with matchedModels := E.expansionModels, expansionModels := ∅ }

theorem restore_finite {E : LocalData} (hm : E.matchedModels = ∅)
    (a : LocalAssumptions (finiteList E)) : LocalAssumptions E where
  __ := a
  matchedLimits := by
    rw [hm]
    exact vacant.matchedLimits
  expansions R e := R.of_matched (a.matchedLimits R e)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)
    (r : FactorModels (ordinaryList b hAtlas t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

def finiteInputs := finiteList (expansionList b hAtlas t h c w r)

theorem finite_domains :
    (finiteInputs b hAtlas t h c w r).matchedModels = flagGerms b hAtlas t h c w ∧
    (finiteInputs b hAtlas t h c w r).expansionModels = ∅ ∧
    (finiteInputs b hAtlas t h c w r).germs = ∅ ∧
    (finiteInputs b hAtlas t h c w r).siegel = ∅ := ⟨rfl,rfl,rfl,rfl⟩

theorem finite_recover (a : LocalAssumptions (finiteInputs b hAtlas t h c w r)) :
    LocalAssumptions (combinedList b hAtlas t h c) :=
  expansion_recover b hAtlas t h c w r (restore_finite rfl a)

theorem theorem_2_1_at_finite [a : LocalAssumptions (finiteInputs b hAtlas t h c w r)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := finite_recover b hAtlas t h c w r a)) :
    Application b hAtlas t h c hz d (localProof := finite_recover b hAtlas t h c w r a) :=
  theorem_2_1_at b hAtlas t h c hz d (localProof := finite_recover b hAtlas t h c w r a)

theorem theorem_2_1_at_finite_transitions
    [a : LocalAssumptions (omitLengths (finiteInputs b hAtlas t h c w r))]
    (g : Edges (finiteInputs b hAtlas t h c w r)) (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := finite_recover b hAtlas t h c w r (from_edges a g))) :
    Application b hAtlas t h c hz d (localProof := finite_recover b hAtlas t h c w r (from_edges a g)) :=
  theorem_2_1_at_finite b hAtlas t h c w r hz d (a := from_edges a g)

end BMSZ.Theory.GoodIntegral.Actual
