import CombUnipotent.Unitary.UFJointPair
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

/-- A fixed pair is equivalent to two component fixed vectors. -/
theorem paired_orbit_fixed_iff (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (D : K →* (WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F))) (hD : ∀ k, D k = pairedOrbitAction R S k) (x : E) (y : F) : WithLp.toLp 2 (x, y) ∈ realFixedSpace D ↔ x ∈ realFixedSpace R ∧ y ∈ realFixedSpace S := by
  simp only [realFixedSpace_mem]
  constructor
  · intro h
    constructor
    · intro k
      have hk := h k
      rw [hD k, paired_orbit_apply] at hk
      have hk' : (R k x, S k y) = (x, y) := congrArg WithLp.ofLp hk
      exact (Prod.mk.inj hk').1
    · intro k
      have hk := h k
      rw [hD k, paired_orbit_apply] at hk
      have hk' : (R k x, S k y) = (x, y) := congrArg WithLp.ofLp hk
      exact (Prod.mk.inj hk').2
  · rintro ⟨hx, hy⟩ k
    rw [hD k, paired_orbit_apply, hx k, hy k]

end BMSZ.Theory.Paper.JAMS
