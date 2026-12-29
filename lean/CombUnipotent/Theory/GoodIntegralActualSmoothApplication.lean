import CombUnipotent.Theory.GoodIntegralActualApplication
import CombUnipotent.Theory.MixedIntegralSmooth

/-! # The integral proof at one orbit with the compact trace hypotheses -/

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

open GoodSiegel _root_.ACResult
open SiegelRegistered (trim reduced)
open MixedParameter (Key)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b hAtlas t h) (w : TestsAt b hAtlas t h)

theorem smooth_recover (z : LocalAssumptions (smoothList b hAtlas t h c w)) :
    LocalAssumptions (combinedList b hAtlas t h c) :=
  hc_recover b hAtlas t h c w (recoverHC b hAtlas t h c w z)

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

theorem theorem_2_1_at_smooth [a : LocalAssumptions (smoothList b hAtlas t h c w)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := smooth_recover b hAtlas t h c w a)) :
    Application b hAtlas t h c hz d (localProof := smooth_recover b hAtlas t h c w a) :=
  theorem_2_1_at b hAtlas t h c hz d (localProof := smooth_recover b hAtlas t h c w a)

theorem theorem_2_1_at_transitions [a : LocalAssumptions (omitLengths (smoothList b hAtlas t h c w))]
    (g : Edges (combinedList b hAtlas t h c)) (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := smooth_recover b hAtlas t h c w (from_edges a g))) :
    Application b hAtlas t h c hz d (localProof := smooth_recover b hAtlas t h c w (from_edges a g)) :=
  theorem_2_1_at_smooth b hAtlas t h c w hz d (a := from_edges a g)

end BMSZ.Theory.GoodIntegral.Actual
