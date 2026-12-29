import CombUnipotent.Howe.ScalarRegistry
import CombUnipotent.Theory.GoodIntegralActualFinite

/-!
# Real Howe duality for the full finite list

The second part of the pair domain consists of the restricted scalar
pairs of the doubled problems. Its target category is defined by open
quotients of the scalar lift. The proof therefore uses the comparison
of the two coinvariant presentations.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open OscillatorChoice (SmoothAtlas real_length)
open Directional WavefrontRow
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b t h)
  (w : ClassicalAt b t h) (r : FactorModels (ordinaryList b t h c w))

theorem finite_howe (a : SmoothAtlas b) (P : Pair)
    (hp : P ∈ (finiteInputs b t h c w r).howePairs) : P.Howe ∧ P.Closed := by
  rw [(finite_domains b t h c w r).1] at hp
  rcases hp with hp | ⟨Q,_,rfl⟩
  · exact combined_howe b t h c a P hp
  · exact Q.scalar_fields

theorem finite_restore_real (a : SmoothAtlas b)
    (z : LocalAssumptions (remaining M (finiteInputs b t h c w r)))
    (u : Transfers (combinedList b t h c)) : LocalAssumptions (finiteInputs b t h c w r) where
  __ := z
  howeBilinear P hp := (finite_howe b t h c w r a P hp).1
  howeClosure P hp := (finite_howe b t h c w r a P hp).2
  jointHowe := combined_joint b t h c
  przebinda := u
  smoothFinite C hc := by
    obtain ⟨s,k,rfl⟩ := hc
    by_cases e : Parameter.Valid s k
    · exact real_length b a s k e
    exact z.smoothFinite _ ⟨⟨s,k,rfl⟩,s,k,e,rfl⟩

theorem finite_iff_real (a : SmoothAtlas b) :
    LocalAssumptions (finiteInputs b t h c w r) ↔
      LocalAssumptions (remaining M (finiteInputs b t h c w r)) ∧
      Transfers (combinedList b t h c) :=
  ⟨fun z ↦ ⟨restrict_remaining M z,z.przebinda⟩,
    fun ⟨z,u⟩ ↦ finite_restore_real b t h c w r a z u⟩

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

theorem theorem_2_1_at_finite_real (a : SmoothAtlas b)
    [j : LocalAssumptions (remaining M (finiteInputs b t h c w r))]
    (u : Transfers (combinedList b t h c)) (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := finite_recover b t h c w r
      (finite_restore_real b t h c w r a j u))) :
    Application b t h c hz d (localProof := finite_recover b t h c w r
      (finite_restore_real b t h c w r a j u)) :=
  theorem_2_1_at_finite b t h c w r hz d (a := finite_restore_real b t h c w r a j u)

end BMSZ.Theory.GoodIntegral.Actual
