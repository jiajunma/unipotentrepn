import CombUnipotent.Theory.JAMSChangeIsometry
import CombUnipotent.Theory.JAMSGroup

/-! # The change of adapted basis in the full complex group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit

/-- No orientation is chosen in the orthogonal case. -/
def basisTransition {s : Signature} {b c : BasisAt s} (hb : Adapted b) (hc : Adapted c) :
    (family s.kind).fullGroup s.dim :=
  ⟨⟨changeMatrix b c, changeMatrix c b, change_identity b c, change_identity c b⟩,
    basis_change_isometry hb hc⟩

end BMSZ.Theory.Paper.JAMS.Family
