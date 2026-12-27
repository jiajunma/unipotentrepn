import CombUnipotent.Analysis.OpenCellCompactWittGroupQuotient

/-! # Commutation in the covering group for the two Levi factors -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Induction
namespace WittParabolic
variable {H U D Z I : Type*} [Group H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {B : H →* (D →L[ℝ] D)}
namespace Coordinates
variable (W : Coordinates B U Z I)
variable {G : Type*} [Group G] {m : G →* H} {A : G →* (U →L[ℝ] U)}
open ContinuousLinearMap
variable {W} (M : W.Middle A m)


include M in
theorem Middle.comm {r} (hr : r ∈ W.levi) (g) : Commute (B (m g)) (B r) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := W.frame.surjective x
  obtain ⟨z,hz⟩ := (show W.Stable r from hr.1) x.1.2
  obtain ⟨w,hw⟩ := hr.2.2 x.2
  have h₁ (u) := M.split g _ (W.orth u)
  have h₂ (v) := M.split g _ (W.dual_orth v)
  simp only [mul_def,comp_apply,W.frame_apply,map_add,M.action,h₁,h₂,hr.2.1,hz,hw]

include M in
theorem Middle.connected (hc : IsPreconnected (Set.range A)) :
    IsPreconnected (Set.range (B ∘ m)) := by
  let j := W.j.toContinuousLinearMap
  let v := adjoint j
  let f := fun T : U →L[ℝ] U ↦ j.comp (T.comp v) + ((1 : D →L[ℝ] D) - j.comp v)
  have hf : Continuous f :=
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).add continuous_const
  have he : B ∘ m = f ∘ A := by
    funext g
    apply ContinuousLinearMap.ext
    intro x
    have hx (u) : ⟪x-W.j (v x),W.j u⟫_ℝ = 0 := by
      rw [inner_sub_left,W.j.inner_map_map]
      exact sub_eq_zero.mpr (adjoint_inner_left j u x).symm
    change B (m g) x = W.j (A g (v x)) + (x-W.j (v x))
    rw [← M.action,← M.split g _ hx,← map_add,add_sub_cancel]
  rw [he,Set.range_comp]
  exact hc.image f hf.continuousOn

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

include M in
theorem Middle.commute (h : Function.Injective B ∨ (IsClosedMap B ∧ IsPreconnected (Set.range A)))
    (g r) (hr : r ∈ W.levi) : Commute (m g) r := by
  rcases h with hi|⟨hcl,hc⟩
  · apply hi
    rw [map_mul,map_mul,(M.comm hr g).eq]
  apply RadicalCover.commute_connected W.cover hcl (M.connected hc) _
    (Set.range_comp_subset_range _ _) r _ _ (Set.mem_range_self g)
  · exact ⟨1,by simp⟩
  · rintro _ ⟨x,rfl⟩
    exact M.comm hr x

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
