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

end BMSZ.Theory.Paper.JAMS.Family
