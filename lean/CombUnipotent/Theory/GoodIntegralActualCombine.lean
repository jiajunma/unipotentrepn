import CombUnipotent.Theory.GoodIntegralActualMain
import CombUnipotent.Theory.GoodIntegralActualRecovered

/-! # One domain for the geometric and transfer inputs of the fixed plan -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open SiegelEndpoint (endpoint)
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (f : FrameChoices b hAtlas t h F) (c : CharacterCycles b hAtlas t h F)

/-- Add precisely the marked induction frames and the single parabolic
problem per available row. No Siegel decomposition enters this list. -/
def combined : LocalData :=
  let g := selected b hAtlas t h F f c
  let d := (scope b hAtlas t h F)
  { d with
    inductionFrames := fun S ↦ d.inductionFrames S ∪ g.inductionFrames S
    parabolics := d.parabolics ∪ g.parabolics }

end BMSZ.Theory.GoodIntegral.Actual
