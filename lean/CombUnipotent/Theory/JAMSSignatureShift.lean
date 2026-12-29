import CombUnipotent.Theory.JAMSNeutralEvaluation
import CombUnipotent.Theory.JAMSSignatureSizes

/-! # The weight on the six original signatures with their actual dual orbits -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit DualPart

theorem classical_parameter_shift {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (H : matrixDiagonal (family s.kind)
    s.dim) :
    weight (Neutral.values xs) H.val = neutralFunctional (family s.kind) s.dim (Neutral.values
      xs) H - (2 : ℂ)⁻¹ * ∑ p ∈ classicalSlots (family s.kind) s.dim, (H.val.val p.1 p.1 -
      H.val.val p.2 p.2) := by
  exact neutral_weight_split (signature_classicalSize s) (Neutral.values xs) (classical_parameter_length ho hd) H

end BMSZ.Theory.Paper.JAMS.Family
