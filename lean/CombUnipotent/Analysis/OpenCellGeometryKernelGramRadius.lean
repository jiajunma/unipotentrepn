import CombUnipotent.Analysis.OpenCellGeometryKernelGramFlag

/-! # Smooth radius from the inverse matrix on the ambient group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel Packing MeasureTheory Filter Topology ContDiff
open scoped Classical InnerProductSpace

namespace Gram
variable {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
variable {G H S X U : Type*} [Group G] [Group H] [Group S] [Group X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)} {ι : G →* H} {η : S →* H}
  {P : Blocks A B ι η}

namespace Flag
variable (F : Flag P Z) {κ : X →* H}

theorem metric (hk : ∀ k z, ‖B (κ k) z‖ ≤ ‖z‖)
    (hp : ∀ z, ‖P.p z‖ ≤ ‖z‖) (hj : ∀ u, ‖P.j u‖ ≤ ‖u‖)
    {h : H} {g : G} {k : X} (he : ∃ s, h = η s * (ι g⁻¹ * κ k)) (u : U) :
    ‖residual (F.subspace h) (B h⁻¹ (P.j u))‖ = ‖A g u‖ := by
  obtain ⟨s,rfl⟩ := he
  have hi : ∀ z, ‖B (κ k)⁻¹ z‖ = ‖z‖ := by
    intro z
    rw [← map_inv κ,norm_compact hk]
  let L : D →ₗᵢ[ℝ] D := ⟨(B (κ k)⁻¹).toLinearMap,hi⟩
  have hv (z) :
      ⟪F.subspace (η s * (ι g⁻¹ * κ k)) z,B (κ k)⁻¹ (P.j (A g u))⟫_ℝ = 0 := by
    obtain ⟨w,hw⟩ := F.translate_subspace s g (κ k) z
    rw [hw]
    exact (L.inner_map_map _ _).trans (F.perpendicular w (A g u))
  rw [residual_eq (F.injective _) hv (F.translate_middle _ _ _ _),hi]
  apply le_antisymm (hj _)
  exact le_trans (le_of_eq (congrArg norm (P.retract (A g u))).symm) (hp _)

variable {V Λ : Type*} [Fintype Λ] [NormedAddCommGroup V] [NormedSpace ℝ V]

include F in
theorem smooth_radius (o : OrthonormalBasis Λ ℝ U)
    (hk : ∀ k z, ‖B (κ k) z‖ ≤ ‖z‖)
    (hp : ∀ z, ‖P.p z‖ ≤ ‖z‖) (hj : ∀ u, ‖P.j u‖ ≤ ‖u‖)
    {h : V → H} (hh : ContDiff ℝ ∞ (graph B ∘ h))
    {g : V → G} {k : V → X} (he : ∀ z, ∃ s, h z = η s * (ι (g z)⁻¹ * κ (k z))) :
    ContDiff ℝ ∞ (fun z ↦ radius o (A (g z))) := by
  have hi : ContDiff ℝ ∞ (fun z ↦ B (h z)⁻¹) := hh.snd
  have ht : ContDiff ℝ ∞ (fun z ↦ F.subspace (h z)) :=
    hi.clm_comp contDiff_const
  unfold radius
  apply ContDiff.sum
  intro i _
  apply contDiff_const.add
  have e (z) := F.metric hk hp hj (he z) (o i)
  simp_rw [← e]
  exact ContDiff.norm_sq ℝ (smooth (fun z ↦ F.injective (h z)) ht
    (hi.clm_apply contDiff_const))

end Flag
end Gram
end BMSZ.Analysis.OpenCell.Induction
