import CombUnipotent.Theory.GoodIntegralActualGroups

/-! # Transport of the fixed real group and its Lie algebra -/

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

def underlying : Catalog (core D) M :=
  fun s z h ↦ {b s z h with registered := (b s z h).registered}

theorem same_models : OscillatorChoice.models (underlying b) = OscillatorChoice.models b := rfl

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

def underlyingLie : LieModels (underlying b) :=
  fun s z v ↦ {t s z v with iso := (t s z v).iso}

include h in
theorem underlyingWeak (s z v) : WeakCategory (underlying b s z v) := by
  obtain ⟨a,c,e,f,g,l,u⟩ := h s z v
  exact ⟨a,c,e,f,g,l,u⟩

def lie : LieModels (forms b) :=
  OscillatorChoice.lie (underlying b) (underlyingLie b t)

include t h in
theorem groups : Groups (forms b) :=
  OscillatorChoice.groups (underlying b) (underlyingLie b t) (underlyingWeak b h)

theorem same_base (s z v) : (forms b s z v).base = (b s z v).base := rfl

theorem same_stage [LocalAssumptions D] [LocalAssumptions (core D)] :
    (forms b).stages = b.stages := rfl

end BMSZ.Theory.GoodIntegral.Actual
