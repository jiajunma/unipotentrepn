import CombUnipotent.Analysis.OpenCellCompactCayleySkew

/-! # Differentiable matrix germs in finite covers and stabilizers -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Cayley
variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (F : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (a : I → W →ₗ[ℝ] W)
variable [FiniteDimensional ℝ W]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  {T : G →* (W →L[ℝ] W)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stable (S : Submodule ℝ W) {X : W →L[ℝ] W}
    (h : ∀ u ∈ S, X u ∈ S) (hu : IsUnit (1-X)) (w : W) (hw : w ∈ S) :
    forward X w ∈ S := by
  let L := (1-X).toLinearMap.restrict (show ∀ u ∈ S, (1-X) u ∈ S from
    fun u h' ↦ S.sub_mem h' (h u h'))
  have hi : Function.Injective L := fun u v he ↦
    Subtype.ext ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).1 (congrArg Subtype.val he))
  obtain ⟨u,h₁⟩ := LinearMap.injective_iff_surjective.mp hi ⟨_,hw⟩
  have he : (1-X) u = w := congrArg Subtype.val h₁
  rw [← he,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,
    forward,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]
  exact S.add_mem u.prop (h _ u.prop)

theorem curve (ht : IsClosedMap T) (hk : {g | T g = 1}.Finite)
    (L : E →L[ℝ] (W →L[ℝ] W)) (hl : ∀ x, L x ∈ lie F a)
    (him : ∀ x, IsUnit (1-(2:ℝ)⁻¹ • L x) → Function.Bijective (chart (R := W →L[ℝ] W) (L x)) →
      group F a (chart (L x)) → chart (L x) ∈ Set.range T) :
    ∃ u : E → G, u 0 = 1 ∧ ContinuousAt u 0 ∧ HasStrictFDerivAt (T ∘ u) L 0 := by
  have h0 : (chart ∘ L) 0 = 1 := by rw [Function.comp_apply,map_zero,chart_zero]
  have hc := (derivative L).continuousAt.tendsto
  rw [h0] at hc
  have hh : ∀ᶠ x in 𝓝 0, (chart ∘ L) x ∈ Set.range T := by
    have hu : ∀ᶠ x : E in 𝓝 0, IsUnit (1-(2:ℝ)⁻¹ • L x) := by
      have h : Continuous (fun x : E ↦ 1-(2:ℝ)⁻¹ • L x) := by fun_prop
      exact (Units.isOpen.preimage h).mem_nhds (by simp)
    filter_upwards [hu,hc.eventually (Units.isOpen.mem_nhds isUnit_one)] with x hx h'
    exact him x hx (ContinuousLinearMap.isUnit_iff_bijective.mp h')
      (skew_forward F a _ ((lie F a).smul_mem _ (hl x)) hx)
  obtain ⟨u,h₁,h₂,h₃⟩ := germ ht hk _ hc hh h0
  exact ⟨u,h₁,h₂,(derivative L).congr_of_eventuallyEq h₃.symm⟩

theorem frame_of_lie (hc : Continuous T) (hk : {g | T g = 1}.Finite)
    (ht : ∀ g, group F a (T g))
    (u : lie F a → G) (hd : HasStrictFDerivAt (T ∘ u) (lie F a).subtypeL 0) :
    Nonempty (Extension.MatrixFrame T u) := by
  have h : Tendsto T (𝓝 1) (𝓝 1) := by simpa using hc.tendsto 1
  apply frame _ T _ hc (local_inj hk) _ hd
  filter_upwards [h.eventually near_read] with g hg
  exact group_back F a (T g) (ht g) hg.1
end Cayley
end Compact
end BMSZ.Analysis.OpenCell
