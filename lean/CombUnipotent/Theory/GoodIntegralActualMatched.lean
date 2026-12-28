import CombUnipotent.Theory.GoodIntegralActualExpansionApplication
import CombUnipotent.Theory.WavefrontFourierMatched
import CombUnipotent.Theory.GoodIntegralOscillatorLadderLower

/-! # Computing the exponents and the Fourier measures in the application -/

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

/-- Only finite Howe theory on the smaller quaternionic rows.
At complex dimension two there is no nontrivial smaller source. -/
def SmallerFinite : Prop :=
  ∀ [LocalAssumptions (core b)], ∀ u : Tests b, ∀ i,
    let P := (standard b u i).problem
    ∀ hc : P.s = .Cstar, LowerFamily.Ordinary P hc

theorem smaller_iff : SmallerSimple b ↔ SmallerFinite b := by
  constructor
  · intro a z u i P hc
    exact (LowerFamily.tests_iff_ordinary P hc).mp
      ((LowerFamily.tests_iff P hc).mpr (a u i hc))
  intro a z u i P hc
  exact LowerFamily.simple_of_ordinary P hc (a u i hc)

def omitExpansions (E : LocalData) : LocalData := {E with expansionModels := ∅}

theorem restore_matched {E : LocalData} (a : LocalAssumptions (omitExpansions E))
    (v : ∀ R ∈ E.expansionModels, R.Matched) : LocalAssumptions E :=
  {a with expansions := fun R hR ↦ R.of_matched (v R hR)}

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b t h) (w : ClassicalAt b t h)
    (r : FactorModels (ordinaryList b t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

def transitionList := upperList b (expansionList b t h c w r)

def ordinaryInputs := omitExpansions (omitLengths (transitionList b t h c w r))

theorem ordinary_empty :
    (ordinaryInputs b t h c w r).expansionModels = ∅ ∧
    (ordinaryInputs b t h c w r).scalarSeries = ∅ ∧
    (ordinaryInputs b t h c w r).germs = ∅ ∧
    (ordinaryInputs b t h c w r).siegel = ∅ := ⟨rfl,rfl,rfl,rfl⟩

variable [a : LocalAssumptions (ordinaryInputs b t h c w r)]
    (v : ∀ R ∈ flagGerms b t h c w, R.Matched)
    (g : Edges (transitionList b t h c w r)) (u : SmallerFinite b)

include a v g u in
theorem from_matched : LocalAssumptions (combinedList b t h c) :=
  from_expansions b t h c w r
    (restore_matched (E := omitLengths (transitionList b t h c w r)) a v)
    g ((smaller_iff b).mpr u)

theorem theorem_2_1_at_matched (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := from_matched b t h c w r v g u)) :
    Application b t h c hz d (localProof := from_matched b t h c w r v g u) :=
  theorem_2_1_at b t h c hz d (localProof := from_matched b t h c w r v g u)

end BMSZ.Theory.GoodIntegral.Actual
