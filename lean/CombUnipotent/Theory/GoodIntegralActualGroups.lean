import CombUnipotent.Howe.RealCatalog
import CombUnipotent.Theory.GoodIntegralOscillatorRows
import CombUnipotent.Theory.GoodIntegralFixedInduced
import CombUnipotent.Theory.SiegelRegisteredSameIdeal

/-! # Howe theory only for the oscillator actions of the catalog -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

/-- The category list records the original atlas. The oscillator pairs will
be identified by the two group charts. No lift or Siegel family is used here. -/
def core : LocalData :=
  { D with
    smoothCategories := {C | ∃ s z, C = category ((OscillatorChoice.models b).atlas s z)}
    globalizations := ∅
    principalGroups := ∅
    characterFamilies := ∅
    topFamilies := ∅
    germs := ∅
    expansionModels := ∅
    matchedModels := ∅
    regularModels := ∅
    nuclearModels := ∅
    kernelProblems := ∅
    scalarSeries := ∅
    orbitFrames := fun _ ↦ ∅
    fullLifts := fun _ ↦ ∅
    siegel := ∅ }

/-- On a valid pair the two charts identify the actual smooth categories
and the normalized oscillator. The core contributes no Howe theorem. -/
theorem registered (hAtlas : OscillatorChoice.SmoothAtlas b) :
    (OscillatorChoice.models b).Registered (core b) where
  categories s z := ⟨s,z,rfl⟩
  pairs s z w h := OscillatorChoice.real_model b hAtlas s z w h.1 h.2

/-- The same real form in a different list of local assumptions. -/
def forms : Catalog (core b) (OscillatorChoice.models b) :=
  fun s z h ↦ {OscillatorChoice.catalog b s z h with registered := (b s z h).registered}

end BMSZ.Theory.GoodIntegral.Actual
