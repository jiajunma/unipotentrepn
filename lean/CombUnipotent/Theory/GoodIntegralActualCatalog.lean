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
variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

theorem listed : ∀ s z v, (reduced (scope b hAtlas t h F)).enveloping (forms b s z v).R :=
  fun s z v ↦ (b s z v).registered

def output : Catalog (reduced (scope b hAtlas t h F)) (OscillatorChoice.models b) :=
  change (forms b) (listed b hAtlas t h F)

theorem howe : (OscillatorChoice.models b).Registered (reduced (scope b hAtlas t h F)) :=
  ⟨(registered b hAtlas).categories,(registered b hAtlas).pairs⟩

def model : LieModels (output b hAtlas t h F) :=
  changed (forms b) (listed b hAtlas t h F) (lie b t)

attribute [local instance] SiegelRegistered.assumptions
variable [LocalAssumptions (trim (scope b hAtlas t h F))]

theorem stages : (output b hAtlas t h F).stages = (forms b).stages := rfl

theorem same_oscillator :
    (OscillatorChoice.models b).tensors (howe b hAtlas t h F).stable =
      (OscillatorChoice.models b).tensors (registered b hAtlas).stable := rfl

end BMSZ.Theory.GoodIntegral.Actual
