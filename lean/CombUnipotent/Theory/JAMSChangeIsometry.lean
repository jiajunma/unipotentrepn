import CombUnipotent.Theory.JAMSChangeIdentities

/-! # Isometry and the conjugation formula on the six defining representations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit

theorem basis_change_isometry {s : Signature} {b c : BasisAt s} (hb : Adapted b) (hc : Adapted c)
    :
    (changeMatrix b c)ᵀ * (family s.kind).gram s.dim * changeMatrix b c = (family s.kind).gram
      s.dim := by
  have h := gramAt_change b c
  rw [(adapted_gram_iff b).mp hb, (adapted_gram_iff c).mp hc] at h
  exact h.symm

theorem classicalMatrix_change {s : Signature} (b c : BasisAt s) (g : (standardGroup s).G) :
    classicalMatrix c g = changeMatrix c b * classicalMatrix b g * changeMatrix b c := by
  rw [classicalMatrix_columns c g, classicalMatrix_columns b g]
  rw [columnOperator_change b c
    ((standardGroup s).native.defining.data.rep g).val.toLinearMap]
  rw [LinearMap.toMatrix'_comp (coordinateChange c b)
    ((columnOperator b ((standardGroup s).native.defining.data.rep g).val.toLinearMap).comp
      (coordinateChange b c))]
  rw [LinearMap.toMatrix'_comp
    (columnOperator b ((standardGroup s).native.defining.data.rep g).val.toLinearMap)
    (coordinateChange b c)]
  simp only [changeMatrix, mul_assoc]

end BMSZ.Theory.Paper.JAMS.Family
