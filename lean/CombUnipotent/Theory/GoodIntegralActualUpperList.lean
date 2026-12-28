import CombUnipotent.Theory.GoodIntegralActualLowerSimple

/-! # Removing lower oscillator models from a list of local hypotheses -/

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

variable {D : LocalData} {M : Models} (b : Catalog D M)

open OscillatorChoice.Rallis

/-- Only the covering pairs of the original upper-family construction. -/
def upperList (E : LocalData) : LocalData :=
  { E with oscillatorTests := {P | ∃ a : LocalAssumptions (core b),
      P ∈ @Problems D M b a} }

/-- The smaller quotients are indexed by the same upper construction.
No smaller quotient with unrelated ranks is tested here. -/
def SmallerSimple : Prop :=
  ∀ [LocalAssumptions (core b)], ∀ u : Tests b, LowerSimple b u

def flagDomain : Set OscillatorChoice.Rallis.Problem :=
  {P | ∃ a : LocalAssumptions (core b), P ∈ (@testList D M b a).oscillatorTests}

variable {E : LocalData} (hE : E.oscillatorTests = flagDomain b)
include hE

theorem upper_iff :
    LocalAssumptions E ↔ LocalAssumptions (upperList b E) ∧ SmallerSimple b := by
  constructor
  · intro a
    constructor
    · refine {a with oscillatorModel := ?_}
      rintro P ⟨u,hP⟩
      apply a.oscillatorModel
      rw [hE]
      exact ⟨u,.inl hP⟩
    intro u e
    apply (lower_simple_iff b e).mp
    intro P hP
    apply a.oscillatorModel
    rw [hE]
    exact ⟨u,.inr ⟨e,hP⟩⟩
  rintro ⟨a,s⟩
  refine {a with oscillatorModel := ?_}
  intro P hp
  rw [hE] at hp
  obtain ⟨u,hp⟩ := hp
  let _ := u
  rcases hp with h|⟨e,h⟩
  · exact a.oscillatorModel _ ⟨u,h⟩
  exact (lower_simple_iff b e).mpr (s e) P h

theorem restore (a : LocalAssumptions (upperList b E)) (s : SmallerSimple b) :
    LocalAssumptions E := (upper_iff b hE).mpr ⟨a,s⟩

end BMSZ.Theory.GoodIntegral.Actual
