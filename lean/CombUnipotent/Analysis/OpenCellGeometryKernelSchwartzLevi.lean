import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzDet

/-! # The representation and compact-factor identities on the middle block -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {G H S U D : Type*} [Group G] [Group H] [Group S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)} {ι : G →* H} {η : S →* H}

namespace Blocks
variable (P : Blocks A B ι η)

theorem embeds (g : G) (u : U) : B (ι g) (P.j u) = P.j (A g u) := by
  rw [P.block]
  change P.j (A g (P.p (P.j u))) + (P.j u - P.j (P.p (P.j u))) = _
  rw [P.retract,sub_self,add_zero]

include P in
theorem one (u : U) : A 1 u = u := by
  have h := P.embeds 1 u
  rw [map_one,map_one] at h
  have e := congrArg P.p h
  change P.p (P.j u) = P.p (P.j (A 1 u)) at e
  rw [P.retract,P.retract] at e
  exact e.symm

include P in
theorem mul (g h : G) (u : U) : A (g*h) u = A g (A h u) := by
  have e : P.j (A (g*h) u) = P.j (A g (A h u)) := by
    rw [← P.embeds,map_mul,map_mul]
    change B (ι g) (B (ι h) (P.j u)) = _
    rw [P.embeds,P.embeds]
  exact Function.LeftInverse.injective (show Function.LeftInverse P.p P.j from P.retract) e

include P in
theorem continuous [TopologicalSpace H] [TopologicalSpace G]
    (hp : IsProperMap (graph B)) (hi : Continuous ι) : Continuous A := by
  have he : A = fun g ↦ P.p.comp ((B (ι g)).comp P.j) := by
    funext g
    simpa only [map_one,mul_one] using (P.compress g 1).symm
  rw [he]
  exact continuous_const.clm_comp ((hp.continuous.fst.comp hi).clm_comp continuous_const)

theorem short (hp : ∀ z, ‖P.p z‖ ≤ ‖z‖) (hj : ∀ u, ‖P.j u‖ ≤ ‖u‖)
    {g : G} {k : H} (hk : ∀ z, ‖B k⁻¹ z‖ ≤ ‖z‖)
    (h : ∃ s, ι g⁻¹ = η s * k) (u : U) : ‖A g u‖ ≤ ‖u‖ := by
  obtain ⟨s,hs⟩ := h
  have h₁ : ι g * η s = k⁻¹ := by
    rw [map_inv] at hs
    rw [← inv_inv (ι g),hs,mul_inv_rev,inv_mul_cancel_right]
  rw [← P.compress g s,h₁]
  exact (hp _).trans ((hk _).trans (hj _))

include P in
theorem isometry {g : G} (hg : ∀ u, ‖A g u‖ ≤ ‖u‖) (hi : ∀ u, ‖A g⁻¹ u‖ ≤ ‖u‖) :
    ∃ L : U ≃ₗᵢ[ℝ] U, ∀ u, A g u = L u := by
  have hl (u) : A g⁻¹ (A g u) = u := by rw [← P.mul,inv_mul_cancel,P.one]
  have hr (u) : A g (A g⁻¹ u) = u := by rw [← P.mul,mul_inv_cancel,P.one]
  let L : U ≃ₗᵢ[ℝ] U := {
    toLinearEquiv := { (A g).toLinearMap with
      invFun := A g⁻¹
      left_inv := hl
      right_inv := hr }
    norm_map' := fun u ↦ le_antisymm (hg u) (by
      change ‖u‖ ≤ ‖A g u‖
      simpa only [hl] using hi (A g u)) }
  exact ⟨L,fun _ ↦ rfl⟩

end Blocks
end Packing
end BMSZ.Analysis.OpenCell.Induction
