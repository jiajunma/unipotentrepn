import CombUnipotent.Unitary.UFJointTranslate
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

/-- The paired readings are exactly the image of the diagonal orbit. -/
theorem paired_orbit_range
    (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F))
    (D : K →* (WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F)))
    (hD : ∀ k, D k = pairedOrbitAction R S k)
    (A : E →L[ℝ] X) (B : F →L[ℝ] Y) (x : E) (y : F) :
    (pairedOrbitOutput A B) '' (Set.range fun k => D k (WithLp.toLp 2 (x, y))) =
      Set.range fun k => (A (R k x), B (S k y)) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (paired_orbit_read R S D hD A B x y k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨D k (WithLp.toLp 2 (x, y)), ⟨k, rfl⟩,
      paired_orbit_read R S D hD A B x y k⟩

end BMSZ.Theory.Paper.JAMS
