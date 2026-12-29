import CombUnipotent.Theory.GoodIntegralOscillatorTests

/-! # Only the oscillator models occurring in a chosen family are needed -/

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

open OscillatorChoice OscillatorChoice.SignatureData
variable [LocalAssumptions (core D)]

def Problems : Set OscillatorChoice.Rallis.Problem :=
  {r | ∃ i k, (initial b i).problem k = r}

def Tests : Prop := ∀ i k, ((initial b i).problem k).Model

theorem tests_iff : Tests b ↔ ∀ r ∈ Problems b, r.Model := by
  constructor
  · rintro e _ ⟨i,k,rfl⟩
    exact e i k
  exact fun h i k ↦ h _ ⟨i,k,rfl⟩

theorem restrict (g : OscillatorChoice.Rallis.ClassicalInput) : Tests b :=
  fun i k ↦ OscillatorChoice.Rallis.all_models.mp g ((initial b i).problem k)

variable (w : Tests b)

def diagram (i : Index (forms b).stages) :
    OscillatorChoice.Input (forms b).stages i.p i.hd :=
  ⟨_,_,(initial b i).on_family (w i),selected_eq _⟩

def standard : Choices (forms b).stages :=
  fun i ↦
    let a := diagram b w i
    let P := program (forms b).stages i.p i.hd
    ⟨a,picked P,a.Z.family.coordinates (picked P) P.setup P.member⟩

theorem same_flags (g : OscillatorChoice.Rallis.ClassicalInput) :
    standard b w = choices b g := rfl

end BMSZ.Theory.GoodIntegral.Actual
