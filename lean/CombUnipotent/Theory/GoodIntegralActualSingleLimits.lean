import CombUnipotent.Theory.GoodIntegralActualCharacterInputs
import CombUnipotent.Theory.WavefrontKCoordinates

/-! # Theorem 2.1 at actual compact quotient normalizations -/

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

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)
    (r : FactorModels (ordinaryList b hAtlas t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

open WavefrontRow.Incidence.Germs

/-- The range and rank conditions used in the one-branch density calculation
hold at every flag which can occur in the induction. -/
theorem realized_entry (R : ScopedCharacter) (e : R ∈ flagGerms b hAtlas t h c w) :
    Realized R := by
  obtain ⟨a,i,f,rfl⟩ := e
  let _ := a
  exact realized_germ b hAtlas t h (actualChoices b) c (ordinaryTests b hAtlas t h w).tests i f

/-- Only the separate germ limits and their ordinary group coordinates.
The comparison on the incidence variety is proved from these data. -/
def SingleAt := ∀ R ∈ flagGerms b hAtlas t h c w, Nonempty R.SingleLimits

theorem at_scale (a : SingleAt b hAtlas t h c w) (R : ScopedCharacter) (e : R ∈ flagGerms b hAtlas t h c w) :
    R.Matched := by
  have g := realized_entry b hAtlas t h c w R e
  exact R.matched_of_single g.positive g.dimension g.columns (a R e).some

def noLimits (E : LocalData) : LocalData := { E with matchedModels := ∅ }

theorem single_restore {E : LocalData} (g : E.matchedModels = flagGerms b hAtlas t h c w)
    (a : LocalAssumptions (noLimits E)) (l : SingleAt b hAtlas t h c w) : LocalAssumptions E where
  __ := a
  matchedLimits R hR := at_scale b hAtlas t h c w l R (g ▸ hR)

def singleInputs := noLimits (characterInputs b hAtlas t h c w r)

theorem single_domains :
    let E := singleInputs b hAtlas t h c w r
    E.principalGroups = ∅ ∧ E.siegel = ∅ ∧ E.scalarSeries = ∅ ∧
    E.matchedModels = ∅ ∧ E.expansionModels = ∅ ∧ E.germs = ∅ ∧ E.topFamilies = ∅ ∧
    E.smoothCategories = (core b).smoothCategories :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem single_recover (a : LocalAssumptions (singleInputs b hAtlas t h c w r))
    (l : SingleAt b hAtlas t h c w) : LocalAssumptions (combinedList b hAtlas t h c) :=
  character_recover b hAtlas t h c w r (single_restore b hAtlas t h c w rfl a l)

theorem theorem_2_1_by_single_limits [a : LocalAssumptions (singleInputs b hAtlas t h c w r)]
    (l : SingleAt b hAtlas t h c w)
    (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := single_recover b hAtlas t h c w r a l)) :
    Application b hAtlas t h c hz d (localProof := single_recover b hAtlas t h c w r a l) :=
  theorem_2_1_at b hAtlas t h c hz d (localProof := single_recover b hAtlas t h c w r a l)

end BMSZ.Theory.GoodIntegral.Actual
