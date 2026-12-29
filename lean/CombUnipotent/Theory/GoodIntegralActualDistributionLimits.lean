import CombUnipotent.Theory.GoodIntegralActualSingleLimits
import CombUnipotent.Theory.GoodIntegralOscillatorCWOrderList

/-! # Theorem 2.1 with ambient distributions and separate single-group limits -/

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

open OscillatorChoice.Rallis.CW.Images.Ordinary

variable (χ : Distributions (beforeAmbients b hAtlas t h c w r))

def orderInputs := noLimits (omitLengths (orderList (beforeAmbients b hAtlas t h c w r) χ))

theorem order_domains :
    let E := orderInputs b hAtlas t h c w r χ
    E.principalGroups = ∅ ∧ E.scalarSeries = ∅ ∧ E.siegel = ∅ ∧
    E.germs = ∅ ∧ E.matchedModels = ∅ ∧ E.expansionModels = ∅ ∧ E.topFamilies = ∅ ∧
    E.regularModels = (singleInputs b hAtlas t h c w r).regularModels ∧
    E.smoothCategories = (singleInputs b hAtlas t h c w r).smoothCategories :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem order_recover (a : LocalAssumptions (orderInputs b hAtlas t h c w r χ))
    (j : orderTraces (beforeAmbients b hAtlas t h c w r) χ) (l : SingleAt b hAtlas t h c w) :
    LocalAssumptions (combinedList b hAtlas t h c) := by
  apply finite_recover b hAtlas t h c w r
  rw [← recover_ambients]
  refine order_restrict _ χ ?_ j
  apply restore_lengths
  exact single_restore b hAtlas t h c w rfl a l

theorem theorem_2_1_by_order [a : LocalAssumptions (orderInputs b hAtlas t h c w r χ)]
    (j : orderTraces (beforeAmbients b hAtlas t h c w r) χ) (l : SingleAt b hAtlas t h c w)
    (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := order_recover b hAtlas t h c w r χ a j l)) :
    Application b hAtlas t h c hz d (localProof := order_recover b hAtlas t h c w r χ a j l) :=
  theorem_2_1_at b hAtlas t h c hz d (localProof := order_recover b hAtlas t h c w r χ a j l)

end BMSZ.Theory.GoodIntegral.Actual
