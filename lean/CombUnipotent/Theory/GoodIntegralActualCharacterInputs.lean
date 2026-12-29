import CombUnipotent.Theory.GoodIntegralActualFinite
import CombUnipotent.Theory.GoodIntegralActualNoLength

/-! # Classification from ordinary characters and Howe pairings on the specified groups -/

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

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)
    (r : FactorModels (ordinaryList b hAtlas t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

open OscillatorChoice.Rallis.CW

/-- The doubled groups have already been used to form the sets of pairs
and admissible characters. Their names and the optional transition rows can now be erased. -/
def characterInputs : LocalData :=
  { finiteInputs b hAtlas t h c w r with principalGroups := ∅, scalarSeries := ∅ }

theorem character_domains :
    let E := characterInputs b hAtlas t h c w r
    E.principalGroups = ∅ ∧ E.siegel = ∅ ∧
    E.expansionModels = ∅ ∧ E.germs = ∅ ∧ E.matchedModels = flagGerms b hAtlas t h c w ∧
    E.scalarSeries = ∅ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem character_recover (a : LocalAssumptions (characterInputs b hAtlas t h c w r)) :
    LocalAssumptions (combinedList b hAtlas t h c) :=
  finite_recover b hAtlas t h c w r { __ := a }

theorem theorem_2_1_by_characters [a : LocalAssumptions (characterInputs b hAtlas t h c w r)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := character_recover b hAtlas t h c w r a)) :
    Application b hAtlas t h c hz d (localProof := character_recover b hAtlas t h c w r a) :=
  theorem_2_1_at b hAtlas t h c hz d (localProof := character_recover b hAtlas t h c w r a)

/-- Keep all original registrations, including those of the initial catalog.
The extra ordinary characters below replace only the doubled-group tests. -/
def beforeAmbients : LocalData :=
  { finiteInputs b hAtlas t h c w r with characters := D.characters }

theorem recover_ambients :
    Images.Ordinary.onAmbients (beforeAmbients b hAtlas t h c w r) = finiteInputs b hAtlas t h c w r := rfl

variable (χ : Images.Ordinary.Distributions (beforeAmbients b hAtlas t h c w r))

/-- One can register ordinary distributions on all the ambient groups,
without postulating independence on the finite-rank test subspace. -/
def distributionInputs :=
  omitLengths (Images.Ordinary.fullList (beforeAmbients b hAtlas t h c w r) χ)

theorem distribution_domains :
    let E := distributionInputs b hAtlas t h c w r χ
    E.principalGroups = ∅ ∧ E.siegel = ∅ ∧ E.scalarSeries = ∅ ∧
    E.expansionModels = ∅ ∧ E.germs = ∅ ∧ E.matchedModels = flagGerms b hAtlas t h c w :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem distribution_recover (a : LocalAssumptions (distributionInputs b hAtlas t h c w r χ)) :
    LocalAssumptions (combinedList b hAtlas t h c) :=
  finite_recover b hAtlas t h c w r
    (Images.Ordinary.full_restrict (beforeAmbients b hAtlas t h c w r) χ (restore_lengths a))

theorem theorem_2_1_by_distributions
    [a : LocalAssumptions (distributionInputs b hAtlas t h c w r χ)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := distribution_recover b hAtlas t h c w r χ a)) :
    Application b hAtlas t h c hz d (localProof := distribution_recover b hAtlas t h c w r χ a) :=
  theorem_2_1_at b hAtlas t h c hz d (localProof := distribution_recover b hAtlas t h c w r χ a)

end BMSZ.Theory.GoodIntegral.Actual
