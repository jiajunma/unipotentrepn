import CombUnipotent.Theory.JAMSAugmentationKernel

/-! # The paper ideal at zero highest weight is the augmentation kernel -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Continuation.AV

theorem orbitIdeal_augmentation {f : Family} {n : ℕ} {l : List ℤ} (hw : ∀ x : f.Lie n,
    Family.weight l x = 0) (χ : TypeAPacket.Character (f.U n)) (hk : f.kernel n l = fixedKernel χ)
    :
    orbitIdeal (orbitCharacter χ) = TwoSidedIdeal.ker (matrixData f n).augmentation := by
  have hg := orbitIdeal_greatest χ
  rw [← above_kernel χ hk] at hg
  exact TrivialWeight.proper_over_character _ _ hg.1.1 (hg.2 (augmentation_over hw))

end BMSZ.Theory.Paper.JAMS.Family
