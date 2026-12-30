import CombUnipotent.Theory.GoodIntegralActualScope
import CombUnipotent.Theory.GoodIntegralActualChange

/-! # The same enveloping algebras, representations and groups after registration -/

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

open SiegelRegistered (reduced trim)
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

def output : Catalog (reduced (scope b hAtlas t h F)) (OscillatorChoice.models b) :=
  change (forms b) (E := reduced (scope b hAtlas t h F))

def model : LieModels (output b hAtlas t h F) :=
  changed (forms b) (E := reduced (scope b hAtlas t h F)) (lie b t)

attribute [local instance] SiegelRegistered.assumptions

theorem stages : (output b hAtlas t h F).stages = (forms b).stages := rfl

end BMSZ.Theory.GoodIntegral.Actual
