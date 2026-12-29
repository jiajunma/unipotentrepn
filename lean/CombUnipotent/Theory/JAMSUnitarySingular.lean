import CombUnipotent.Theory.JAMSSplitDifferential
import CombUnipotent.Theory.JAMSSplitCriterion

/-! # The singular parameter for both groups in signature (1,1) -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open RankTwo Analysis UnitaryLift

/-- The root and coefficient equations use the transformed differential.
The growth and simplicity hypotheses concern the original action. -/
theorem unitary_split_singular {cv : Bool} {X : Action (Unitary cv (1, 1))}
    (h : SpecialUnitary cv (1, 1) [1, 1] X) : Unitarizable X := by
  have ht := unitary_translates h
  obtain ⟨_, hs, d, hc, hd, hz⟩ := h.1
  obtain ⟨δ, hd', hz'⟩ := split_differential hd hz
  have : PolynormableSpace ℂ X.V := hc.1
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  have hK := lifted_flow hd' rot_mem rot_direction rot_tangent
  have hH := lifted_flow hd' torus_mem torus_direction torus_tangent
  have hF := lifted_flow hd' low_mem low_direction low_tangent
  have he := lifted_transport hd' up_mem up_direction up_tangent
  have hf := lifted_transport hd' low_mem low_direction low_tangent
  have hr := split_roots (X := X) (splitTorus cv) hz'
    (fun t ↦ he ⟨torusGL t, torus_mem t⟩) (fun t ↦ hf ⟨torusGL t, torus_mem t⟩)
  have had := split_shear (X := X) (d := δ) (splitRot cv) (splitLow cv)
    (fun t ↦ hf ⟨rotGL t, rot_mem t⟩) (fun t ↦ hf ⟨lowGL t, low_mem t⟩)
  exact unitary_of_split X (splitRot cv) (splitTorus cv) (splitLow cv) _ _ _ _
    (fun _ : Unit ↦ 1) hs hc (split_rot_direction cv) (split_low_direction cv)
    (split_rot_periodic cv) hK hH hr (split_torus_height cv)
    (coefficient_equations X (splitRot cv) (splitLow cv) _ _ _ hc.2.2.2.1
      (split_rot_direction cv).cont (split_low_direction cv).cont hK hF had) ht

end BMSZ.Theory.Paper.JAMS
