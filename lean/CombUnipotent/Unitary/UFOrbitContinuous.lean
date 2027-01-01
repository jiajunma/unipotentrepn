import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuous real linear map sends a closed convex hull into the closed convex hull of the image. -/
theorem closed_hull_image (C : Set V) (F : V →L[ℝ] W) (v : V) (hv : v ∈ closure (convexHull ℝ C)) : F v ∈ closure (convexHull ℝ (F '' C)) := by
  have h : F v ∈ closure (F '' convexHull ℝ C) :=
    image_closure_subset_closure_image F.continuous
      (show F v ∈ F '' closure (convexHull ℝ C) from ⟨v, hv, rfl⟩)
  change F v ∈ closure (F.toLinearMap '' convexHull ℝ C) at h
  rw [F.toLinearMap.image_convexHull C] at h
  exact h

end BMSZ.Theory.Paper.JAMS
