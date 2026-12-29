import CombUnipotent.Howe.CombinedApplication
import CombUnipotent.Theory.GoodIntegralActualFinite

/-! # Real Howe duality for the matched character list

The scalar tests have already been proved on their two families.
The real charts supply length on each signature used by the parameters.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b hAtlas t h)
  (w : ClassicalAt b hAtlas t h) (r : FactorModels (ordinaryList b hAtlas t h c w))

theorem finite_restore_real
    (z : LocalAssumptions (remaining (finiteInputs b hAtlas t h c w r)))
    (u : Transfers (combinedList b hAtlas t h c)) : LocalAssumptions (finiteInputs b hAtlas t h c w r) where
  __ := z
  przebinda := u

theorem finite_iff_real :
    LocalAssumptions (finiteInputs b hAtlas t h c w r) ↔
      LocalAssumptions (remaining (finiteInputs b hAtlas t h c w r)) ∧
      Transfers (combinedList b hAtlas t h c) :=
  ⟨fun z ↦ ⟨restrict_remaining z,z.przebinda⟩,
    fun ⟨z,u⟩ ↦ finite_restore_real b hAtlas t h c w r z u⟩

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

theorem theorem_2_1_at_finite_real
    [j : LocalAssumptions (remaining (finiteInputs b hAtlas t h c w r))]
    (u : Transfers (combinedList b hAtlas t h c)) (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := finite_recover b hAtlas t h c w r
      (finite_restore_real b hAtlas t h c w r j u))) :
    Application b hAtlas t h c hz d (localProof := finite_recover b hAtlas t h c w r
      (finite_restore_real b hAtlas t h c w r j u)) :=
  theorem_2_1_at_finite b hAtlas t h c w r hz d (a := finite_restore_real b hAtlas t h c w r j u)

end BMSZ.Theory.GoodIntegral.Actual
