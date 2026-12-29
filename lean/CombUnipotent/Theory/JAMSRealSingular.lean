import CombUnipotent.Theory.JAMSRealTranslates
import CombUnipotent.Theory.JAMSRealTransport
import CombUnipotent.Theory.JAMSSplitCriterion

/-! # The singular parameter on the full real group in size two -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open RankTwo Analysis UnitaryLift

/-- The special action at the two equal neutral weights has an invariant
positive definite form on its given space. Both determinant signs act. -/
theorem real_singular {X : Action (RealGL 2)} (h : SpecialA realMatrix [1, 1] X) :
    Unitarizable X := by
  have ht := real_translates h
  obtain ⟨_, hs, d, hc, hd, hz⟩ := h
  have : PolynormableSpace ℂ X.V := hc.1
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  have hK := real_flow hd rot_direction rot_tangent
  have hH := real_flow hd torus_direction torus_tangent
  have hF := real_flow hd low_direction low_tangent
  have he := real_transport hd up_direction up_tangent
  have hf := real_transport hd low_direction low_tangent
  have hr := split_roots torusGL hz (fun t ↦ he (torusGL t)) (fun t ↦ hf (torusGL t))
  have had := split_shear rotGL lowGL (fun t ↦ hf (rotGL t)) (fun t ↦ hf (lowGL t))
  exact unitary_of_split X rotGL torusGL lowGL _ _ _ _ representative hs hc
    rot_direction low_direction rot_periodic hK hH hr torus_height
    (coefficient_equations X rotGL lowGL _ _ _ hc.2.2.2.1 rot_direction.cont
      low_direction.cont hK hF had) ht

end BMSZ.Theory.Paper.JAMS
