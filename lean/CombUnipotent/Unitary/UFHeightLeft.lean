import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Inversion gives invariance on the left. -/
theorem height_left_of_right (C : Subgroup G) (H : G → ℝ) (hs : ∀ g, H g⁻¹ = H g) (hr : ∀ g k : G, k ∈ C → H (g*k) = H g) (x : G) (y : G) (hx : x ∈ C) : H (x*y) = H y := by
  calc
    H (x*y) = H ((x*y)⁻¹) := (hs (x*y)).symm
    _ = H (y⁻¹ * x⁻¹) := by simp
    _ = H y⁻¹ := hr y⁻¹ x⁻¹ (C.inv_mem_iff.mpr hx)
    _ = H y := hs y

end BMSZ.Theory.Paper.JAMS
