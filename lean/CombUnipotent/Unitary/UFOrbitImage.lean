import CombUnipotent.Unitary.UFOrbitProjection
import CombUnipotent.Unitary.UFOrbitClosed
import CombUnipotent.Unitary.UFOrbitOrthogonal
import CombUnipotent.Unitary.UFOrbitContinuous
import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A single continuous observation preserves the common convex combinations. -/
theorem realOrbitHull_simultaneous [CompleteSpace V] (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) (F : V →L[ℝ] W) : ∃ v ∈ realFixedSpace U, (∀ z ∈ realFixedSpace U, inner ℝ (x - v) z = 0) ∧ F v ∈ closure (convexHull ℝ (Set.range fun k => F (U k x))) := by
  letI : CompleteSpace (realFixedSpace U) :=
    completeSpace_coe_iff_isComplete.mpr (realFixedSpace_closed U).isComplete
  have hvproj := realOrbitHull_projection U x
  have hvcl : (realFixedSpace U).starProjection x ∈
      closure (convexHull ℝ (Set.range fun k => U k x)) := by
    simpa only [realOrbitHull] using hvproj
  refine ⟨(realFixedSpace U).starProjection x,
    Submodule.starProjection_apply_mem (realFixedSpace U) x, ?_, ?_⟩
  · intro z hz
    exact realOrbitHull_orthogonal U x _ hvproj z hz
  · have h := closed_hull_image (Set.range fun k => U k x) F _ hvcl
    have himage : F '' (Set.range fun k => U k x) =
        Set.range (fun k => F (U k x)) := by
      ext y
      constructor
      · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨U k x, ⟨k, rfl⟩, rfl⟩
    rw [himage] at h
    exact h

end BMSZ.Theory.Paper.JAMS
