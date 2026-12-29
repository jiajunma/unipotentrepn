import CombUnipotent.Theory.JAMSAdaptedSymmetry
import CombUnipotent.Theory.JAMSBilinearIdentification

/-! # Adapted bases on the actual six classical groups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.Paper.JAMS.AdjointSpace

theorem adapted_exists (s : Signature) :
    ∃ b : BasisAt s, Adapted b := by
  let f : BasisAt s :=
    LinearEquiv.ofFinrankEq _ _ (defining_column_rank s)
  obtain ⟨e, he⟩ :=
    bilinear_identification f
      (standardGroup s).space.nondegenerate
      (gram_nondegenerate (signature_classicalSize s))
      (standardGroup s).space.B_swap
      (gram_signature_swap s)
  refine ⟨e, ?_⟩
  intro i j
  simpa only [Matrix.toBilin'_single] using
    he (Pi.single i 1) (Pi.single j 1)

end BMSZ.Theory.Paper.JAMS.Family
