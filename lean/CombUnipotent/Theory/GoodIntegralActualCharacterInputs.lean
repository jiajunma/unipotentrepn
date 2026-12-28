import CombUnipotent.Theory.GoodIntegralActualFinite
import CombUnipotent.Theory.GoodIntegralOscillatorCWClassical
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

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b t h) (w : ClassicalAt b t h)
    (r : FactorModels (ordinaryList b t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

open OscillatorChoice.Rallis.CW

/-- Added characters live on the actual groups of the specified
principal series. Their generated smooth categories enter once. -/
def characterInputs := omitLengths (Images.replace (finiteInputs b t h c w r))

theorem character_domains :
    let E := characterInputs b t h c w r
    E.oscillatorTests = ∅ ∧ E.principalGroups = ∅ ∧ E.siegel = ∅ ∧
    E.expansionModels = ∅ ∧ E.germs = ∅ ∧ E.matchedModels = flagGerms b t h c w ∧
    E.scalarSeries = ∅ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem character_recover (a : LocalAssumptions (characterInputs b t h c w r)) :
    LocalAssumptions (combinedList b t h c) :=
  finite_recover b t h c w r (Images.restore _ (restore_lengths a))

theorem theorem_2_1_by_characters [a : LocalAssumptions (characterInputs b t h c w r)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := character_recover b t h c w r a)) :
    Application b t h c hz d (localProof := character_recover b t h c w r a) :=
  theorem_2_1_at b t h c hz d (localProof := character_recover b t h c w r a)

variable (χ : Images.Distributions (finiteInputs b t h c w r))

/-- One can register ordinary distributions on all the ambient groups,
without postulating independence on the finite-rank test subspace. -/
def distributionInputs :=
  omitLengths (Images.fullList (finiteInputs b t h c w r) χ)

theorem distribution_domains :
    let E := distributionInputs b t h c w r χ
    E.oscillatorTests = ∅ ∧ E.principalGroups = ∅ ∧ E.siegel = ∅ ∧ E.scalarSeries = ∅ ∧
    E.expansionModels = ∅ ∧ E.germs = ∅ ∧ E.matchedModels = flagGerms b t h c w :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem distribution_recover (a : LocalAssumptions (distributionInputs b t h c w r χ)) :
    LocalAssumptions (combinedList b t h c) :=
  finite_recover b t h c w r (Images.full_restore _ χ (restore_lengths a))

theorem theorem_2_1_by_distributions
    [a : LocalAssumptions (distributionInputs b t h c w r χ)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := distribution_recover b t h c w r χ a)) :
    Application b t h c hz d (localProof := distribution_recover b t h c w r χ a) :=
  theorem_2_1_at b t h c hz d (localProof := distribution_recover b t h c w r χ a)

end BMSZ.Theory.GoodIntegral.Actual
