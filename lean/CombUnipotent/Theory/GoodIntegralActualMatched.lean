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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open OscillatorChoice.Rallis

/-- Only finite Howe theory on the smaller quaternionic rows.
At complex dimension two there is no nontrivial smaller source. -/
def SmallerFinite : Prop :=
  ∀ [LocalAssumptions (core D)], ∀ u : Tests b, ∀ i,
    let P := (standard b u i).problem
    ∀ hc : P.s = .Cstar, LowerFamily.Ordinary P hc

theorem smaller_iff : SmallerSimple b ↔ SmallerFinite b := by
  constructor
  · intro a z u i P hc
    exact (LowerFamily.tests_iff_ordinary P hc).mp
      ((LowerFamily.tests_iff P hc).mpr (a u i hc))
  intro a z u i P hc
  exact LowerFamily.simple_of_ordinary P hc (a u i hc)

theorem smaller_finite : SmallerFinite b :=
  (smaller_iff b).mp (smaller_simple b)

def omitExpansions (E : LocalData) : LocalData := {E with expansionModels := ∅}

theorem restore_matched {E : LocalData} (a : LocalAssumptions (omitExpansions E))
    (v : ∀ R ∈ E.expansionModels, R.Matched) : LocalAssumptions E :=
  {a with expansions := fun R hR ↦ R.of_matched (v R hR)}

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)
    (r : FactorModels (ordinaryList b hAtlas t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

def ordinaryInputs := omitExpansions (omitLengths (expansionList b hAtlas t h c w r))

theorem ordinary_empty :
    (ordinaryInputs b hAtlas t h c w r).expansionModels = ∅ ∧
    (ordinaryInputs b hAtlas t h c w r).scalarSeries = ∅ ∧
    (ordinaryInputs b hAtlas t h c w r).germs = ∅ ∧
    (ordinaryInputs b hAtlas t h c w r).siegel = ∅ := ⟨rfl,rfl,rfl,rfl⟩

variable [a : LocalAssumptions (ordinaryInputs b hAtlas t h c w r)]
    (v : ∀ R ∈ flagGerms b hAtlas t h c w, R.Matched)
    (g : Edges (expansionList b hAtlas t h c w r))

include a v g in
theorem from_matched : LocalAssumptions (combinedList b hAtlas t h c) :=
  from_expansions b hAtlas t h c w r
    (restore_matched (E := omitLengths (expansionList b hAtlas t h c w r)) a v)
    g

theorem theorem_2_1_at_matched (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := from_matched b hAtlas t h c w r v g)) :
    Application b hAtlas t h c hz d (localProof := from_matched b hAtlas t h c w r v g) :=
  theorem_2_1_at b hAtlas t h c hz d (localProof := from_matched b hAtlas t h c w r v g)

end BMSZ.Theory.GoodIntegral.Actual
