import CombUnipotent.Theory.GoodIntegralActualMatched
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryRegistered

/-! # One list of actual oscillator and matched character hypotheses -/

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

/-- The external oscillator input is now just finite Howe theory on
the selected pairs. All integrals and their kernels are recovered. -/
def finiteList (E : LocalData) : LocalData :=
  { E with
    howePairs := E.howePairs ∪ OscillatorChoice.Rallis.Problem.howePair '' E.oscillatorTests
    oscillatorTests := ∅
    matchedModels := E.expansionModels
    expansionModels := ∅ }

theorem restore_finite {E : LocalData} (h : E.oscillatorTests = flagDomain b)
    (hm : E.matchedModels = ∅)
    (a : LocalAssumptions (finiteList E)) : LocalAssumptions E := by
  refine {a with
    howeBilinear := fun P hP ↦ a.howeBilinear P (.inl hP)
    howeClosure := fun P hP ↦ a.howeClosure P (.inl hP)
    matchedLimits := by
      rw [hm]
      exact vacant.matchedLimits
    expansions := fun R e ↦ R.of_matched (a.matchedLimits R e)
    oscillatorModel := ?_}
  intro P hP
  rw [h] at hP
  obtain ⟨z,hP⟩ := hP
  let _ := z
  refine restore_models b ?_ P hP
  intro Q hQ
  exact Q.of_bilinear
    (a.howeClosure _ (.inr ⟨Q,h.symm ▸ (show Q ∈ flagDomain b from ⟨z,hQ⟩),rfl⟩))
    (a.howeBilinear _ (.inr ⟨Q,h.symm ▸ (show Q ∈ flagDomain b from ⟨z,hQ⟩),rfl⟩))

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b t h) (w : ClassicalAt b t h)
    (r : FactorModels (ordinaryList b t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

def finiteInputs := finiteList (expansionList b t h c w r)

theorem finite_domains :
    (finiteInputs b t h c w r).howePairs = (expansionList b t h c w r).howePairs ∪
      OscillatorChoice.Rallis.Problem.howePair '' flagDomain b ∧
    (finiteInputs b t h c w r).matchedModels = flagGerms b t h c w ∧
    (finiteInputs b t h c w r).oscillatorTests = ∅ ∧
    (finiteInputs b t h c w r).expansionModels = ∅ ∧
    (finiteInputs b t h c w r).germs = ∅ ∧
    (finiteInputs b t h c w r).siegel = ∅ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem finite_recover (a : LocalAssumptions (finiteInputs b t h c w r)) :
    LocalAssumptions (combinedList b t h c) :=
  expansion_recover b t h c w r (restore_finite b rfl rfl a)

theorem theorem_2_1_at_finite [a : LocalAssumptions (finiteInputs b t h c w r)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := finite_recover b t h c w r a)) :
    Application b t h c hz d (localProof := finite_recover b t h c w r a) :=
  theorem_2_1_at b t h c hz d (localProof := finite_recover b t h c w r a)

theorem theorem_2_1_at_finite_transitions
    [a : LocalAssumptions (omitLengths (finiteInputs b t h c w r))]
    (g : Edges (finiteInputs b t h c w r)) (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := finite_recover b t h c w r (from_edges a g))) :
    Application b t h c hz d (localProof := finite_recover b t h c w r (from_edges a g)) :=
  theorem_2_1_at_finite b t h c w r hz d (a := from_edges a g)

end BMSZ.Theory.GoodIntegral.Actual
