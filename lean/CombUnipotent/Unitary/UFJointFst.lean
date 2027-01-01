import CombUnipotent.Unitary.UFJointFixed
import CombUnipotent.Unitary.UFJointModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K E F X Y W V : Type} [Group K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every diagonal fixed vector has fixed first component. -/
theorem paired_orbit_fixed_fst (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (D : K →* (WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F))) (hD : ∀ k, D k = pairedOrbitAction R S k) (z : WithLp 2 (E × F)) (hz : z ∈ realFixedSpace D) : z.fst ∈ realFixedSpace R := by
  have hz' : WithLp.toLp 2 (z.fst, z.snd) ∈ realFixedSpace D := by
    change z ∈ realFixedSpace D
    exact hz
  exact ((paired_orbit_fixed_iff R S D hD z.fst z.snd).mp hz').1

end BMSZ.Theory.Paper.JAMS
