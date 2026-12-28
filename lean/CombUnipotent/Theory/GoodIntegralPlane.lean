import CombUnipotent.Analysis.OpenCellCompactPolarPlane

/-! # Orthogonal projections on a maximal isotropic plane -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical InnerProductSpace

namespace Directional.Plane

variable {D I : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {b : I → D →ₗ[ℝ] D}
  (M : Hyperbolic.Space b) (L : Submodule ℝ D)

/-- Data of the real Hilbert space and the chosen maximal isotropic plane. -/
structure Compatible : Prop where
  isometry : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ
  half : Module.finrank ℝ D = 2 * Module.finrank ℝ L
  isotropic : ∀ x ∈ L, ∀ y ∈ L, M.form x y = 0
  stable : ∀ i, ∀ x ∈ L, b i x ∈ L

namespace Compatible
variable {M L} (h : Compatible M L)

include h

omit [FiniteDimensional ℝ D] in
theorem image {x : D} (hx : x ∈ L) : M.R x ∈ Lᗮ :=
  (L.mem_orthogonal' _).mpr fun y hy ↦ h.isotropic y hy x hx

theorem full : (M.R.toLinearMap.comp L.subtype).range = Lᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact h.image x.property
  · have h' : Function.Injective (M.R.toLinearMap.comp L.subtype) :=
      fun _ _ he ↦ Subtype.ext (M.R.injective he)
    rw [LinearMap.finrank_range_of_inj h']
    have h₁ := L.finrank_add_finrank_orthogonal
    have h₂ := h.half
    omega

theorem reverse {x : D} (hx : x ∈ Lᗮ) : M.R x ∈ L := by
  suffices M.R x ∈ Lᗮᗮ by rwa [L.orthogonal_orthogonal] at this
  apply (Lᗮ.mem_orthogonal _).mpr
  intro y hy
  rw [← h.full] at hy
  obtain ⟨u,rfl⟩ := hy
  change ⟪M.R u.val,M.R x⟫_ℝ = 0
  rw [h.isometry]
  exact (L.mem_orthogonal _).mp hx _ u.property

theorem project (x : D) : Lᗮ.starProjection (M.R x) = M.R (L.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (h.image (L.starProjection_apply_mem x))
  rw [← map_sub,L.orthogonal_orthogonal]
  exact h.reverse (Submodule.sub_starProjection_mem_orthogonal x)

theorem project' (x : D) : L.starProjection (M.R x) = M.R (Lᗮ.starProjection x) := by
  rw [Submodule.starProjection_orthogonal_val,map_sub,← h.project,
    Submodule.starProjection_orthogonal_val,sub_sub_cancel]

theorem commute (i : I) (x : D) : L.starProjection (b i x) = b i (L.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (h.stable i _ (L.starProjection_apply_mem x))
  rw [← map_sub]
  obtain ⟨j,hj⟩ := M.transpose i
  apply (L.mem_orthogonal _).mpr
  intro y hy
  rw [hj]
  exact (L.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal x) _
    (h.stable j y hy)

theorem commute' (i : I) (x : D) : Lᗮ.starProjection (b i x) = b i (Lᗮ.starProjection x) := by
  rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_orthogonal_val,
    h.commute,map_sub]

end Compatible
end Directional.Plane

end BMSZ.Theory.GoodIntegral
