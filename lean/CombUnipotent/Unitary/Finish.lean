import CombUnipotent.Unitary.LiftInputs

/-! # Derive all packet conclusions from a nonzero Whittaker test and a rank bound -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

namespace Data
variable (D : Data) (H : D.Inputs) {t : PUP} {x : D.M.R}
include H

theorem finish (hc : x ∈ D.cw t.group) (hb : D.Bound t.group t.shape.colLens x)
    (hu : AtMost (D.cycle t.group t.shape.colLens x) t.signData)
    (hw : ∀ T : D.A.Mat t, D.A.read T = t.signData → D.ModelAt t.group x T.op true) :
    D.Result t x := by
  obtain ⟨T,hT⟩ := D.A.matrix t
  have hn := D.model_nonzero (hw T hT)
  obtain ⟨hs,he⟩ := (H.classical.top t).irreducible (H.classical.series _ _ hc) hb hn hu
  have hs' : D.Simple t.group x := ⟨hc,hs⟩
  have hi := H.classical.primitive t x hs' hb
  exact ⟨hs',hb,hi,H.classical.goodUnitary t ⟨x,hs',hi⟩,he,hw⟩

theorem base (he : t.shape.colLens = []) : D.Result t (D.M.seed t.cover) := by
  have hF := (empty_iff t).mp he
  have hg : t.group = (t.cover,(0,0)) := by
    rw [PUP.group,← t.signature_eq,hF]
    rfl
  apply D.finish H
  · rw [hg]
    exact H.origin.member _
  · rw [hg,he]
    exact H.origin.parameter _
  · rw [hg,he,hF]
    exact H.origin.rank _
  · intro T _
    have hk := T.shape.kill
    rw [he,List.length_nil,pow_zero] at hk
    have hz : T.op = 0 := by rw [← mul_one T.op,hk,mul_zero]
    rw [hz,hg]
    exact H.origin.trivialTest _

end Data

end BMSZ.Theory.UnitaryLift
