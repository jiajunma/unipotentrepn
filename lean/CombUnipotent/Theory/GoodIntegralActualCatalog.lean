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

variable {D : LocalData} {M : Models} (b : Catalog D M)

open SiegelRegistered (reduced trim)
variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

theorem listed : ∀ s z v, (reduced (scope b t h F)).enveloping (forms b s z v).R :=
  fun s z v ↦ (b s z v).registered

def output : Catalog (reduced (scope b t h F)) (OscillatorChoice.models b) :=
  change (forms b) (listed b t h F)

theorem howe : (OscillatorChoice.models b).Registered (reduced (scope b t h F)) :=
  ⟨(registered b).categories,(registered b).pairs⟩

def model : LieModels (output b t h F) :=
  changed (forms b) (listed b t h F) (lie b t)

attribute [local instance] SiegelRegistered.assumptions
variable [LocalAssumptions (trim (scope b t h F))]

theorem stages : (output b t h F).stages = (forms b).stages := rfl

theorem same_oscillator :
    (OscillatorChoice.models b).tensors (howe b t h F).stable =
      (OscillatorChoice.models b).tensors (registered b).stable := rfl

end BMSZ.Theory.GoodIntegral.Actual
