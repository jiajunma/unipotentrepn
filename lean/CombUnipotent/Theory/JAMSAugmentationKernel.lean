import CombUnipotent.Theory.JAMSMatrixAugmentation

/-! # Stability of the augmentation kernel and its vanishing on a module -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Continuation.AV

theorem augmentation_over {f : Family} {n : ℕ} {l : List ℤ} (hw : ∀ x : f.Lie n, Family.weight l x
    = 0) :
    Over l (TwoSidedIdeal.ker (matrixData f n).augmentation) := by
  refine ⟨TrivialWeight.character_proper _, ?_, ?_⟩
  · intro u hu
    exact (TwoSidedIdeal.mem_ker _).mpr (verma_augmentation_zero hw u hu.2.2)
  · intro a ha u hu
    exact (TwoSidedIdeal.mem_ker _).mpr ((augmentation_adjoint a ha u).trans ((TwoSidedIdeal.mem_ker _).mp hu))

theorem augmentation_action_iff {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (d :
    f.U n →ₐ[ℂ] Module.End ℂ V) :
    TwoSidedIdeal.ker (matrixData f n).augmentation ≤ Annihilator.ideal d ↔ ∀ x : f.Lie n, d (ι
      ℂ x) = 0 := by
  change TwoSidedIdeal.ker (matrixData f n).augmentation ≤ TwoSidedIdeal.ker d ↔ _
  constructor
  · intro h x
    apply (TwoSidedIdeal.mem_ker d).mp
    apply h
    apply (TwoSidedIdeal.mem_ker (matrixData f n).augmentation).mpr
    exact (matrixData f n).augment_gen x
  · intro hz u hu
    apply (TwoSidedIdeal.mem_ker d).mpr
    rw [zero_lie_factors d hz]
    exact (congrArg (Algebra.ofId ℂ (Module.End ℂ V))
      ((TwoSidedIdeal.mem_ker (matrixData f n).augmentation).mp hu)).trans
      (map_zero (Algebra.ofId ℂ (Module.End ℂ V)))

end BMSZ.Theory.Paper.JAMS.Family
