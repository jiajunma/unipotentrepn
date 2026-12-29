import CombUnipotent.Theory.JAMSAugmentationGreatest

/-! # Zero highest weight and the action criterion on every native signature -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Continuation.AV

theorem signature_zero_ideal_iff {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hw : ∀ x : (family s.kind).Lie
    s.dim, Family.weight (Neutral.values xs) x = 0) {V : Type} [AddCommGroup V] [Module ℂ V] (d :
    (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V) :
    orbitIdeal (orbitCharacter (classicalChar (family s.kind) s.dim (Neutral.values xs))) ≤
      Annihilator.ideal d ↔ ∀ x : (family s.kind).Lie s.dim, d (ι ℂ x) = 0 := by
  rw [orbitIdeal_augmentation hw (classicalChar (family s.kind) s.dim (Neutral.values xs))
    (signature_kernel_character ho hd)]
  exact augmentation_action_iff d

end BMSZ.Theory.Paper.JAMS.Family
