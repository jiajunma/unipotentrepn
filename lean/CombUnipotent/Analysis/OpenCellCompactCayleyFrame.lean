import CombUnipotent.Analysis.OpenCellCompactCayleyRead

/-! # Linear projections separate matrices near the identity -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Cayley
open ContinuousLinearMap
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (W : Submodule ℝ R)

omit [FiniteDimensional ℝ R] in
theorem proj_eq (p : R →L[ℝ] W) (hp : ∀ x : W, p x = x) :
    p.comp W.subtypeL = (ContinuousLinearEquiv.refl ℝ W).toContinuousLinearMap :=
  ContinuousLinearMap.ext hp

theorem proj_inj (p : R →L[ℝ] W) (hp : ∀ x : W, p x = x) :
    ∃ U ∈ 𝓝 (1:R), ∀ x ∈ U, ∀ y ∈ U, read x ∈ W → read y ∈ W → p x = p y → x = y := by
  have := FiniteDimensional.completeSpace ℝ R
  have hd := p.comp_hasStrictFDerivAt (derivative W.subtypeL)
  rw [proj_eq W p hp] at hd
  let e := hd.toOpenPartialHomeomorph _
  have ht : Tendsto (p ∘ read) (𝓝 1) (𝓝 0) := by
    simpa only [Function.comp_apply,read_one,map_zero] using
      (p.continuous.continuousAt.comp read_cont).tendsto
  let U := {g : R | (p (read g)) ∈ e.source ∧ chart (read g) = g}
  have hu : U ∈ 𝓝 1 := by
    have ha : (p ∘ read) ⁻¹' e.source ∈ 𝓝 1 :=
      ht (e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source)
    filter_upwards [ha,near_read] with g hg hh
    exact ⟨hg,hh.2⟩
  have hx {g} (h : g ∈ U) (hg : read g ∈ W) : e (p (read g)) = p g := by
    change p (chart (p (read g) : R)) = _
    have h₀ : p (read g) = ⟨_,hg⟩ := hp ⟨_,hg⟩
    rw [h₀,h.2]
  refine ⟨U,hu,fun x h y k h₁ h₂ he ↦ ?_⟩
  have heq : (⟨_,h₁⟩ : W) = ⟨_,h₂⟩ := by
    rw [← hp ⟨_,h₁⟩,← hp ⟨_,h₂⟩]
    exact e.injOn h.1 k.1 ((hx h h₁).trans (he.trans (hx k h₂).symm))
  exact h.2.symm.trans ((congrArg chart (congrArg Subtype.val heq)).trans k.2)

theorem frame {G : Type*} [Group G] [TopologicalSpace G] (T : G →* R) (u : W → G)
    (hc : Continuous T) (hi : ∃ s ∈ 𝓝 (1 : G), Set.InjOn T s)
    (hr : ∀ᶠ g in 𝓝 (1:G), read (T g) ∈ W)
    (hd : HasStrictFDerivAt (T ∘ u) W.subtypeL 0) :
    Nonempty (Extension.MatrixFrame T u) := by
  obtain ⟨p,hp⟩ := projection W
  obtain ⟨U,hU,h⟩ := proj_inj W p hp
  obtain ⟨s,hs,hin⟩ := hi
  refine ⟨⟨p,ContinuousLinearEquiv.refl ℝ W,?_,?_⟩⟩
  · have ht : Tendsto T (𝓝 1) (𝓝 1) := by simpa using hc.tendsto 1
    exact ⟨_,inter_mem (inter_mem (ht hU) hr) hs,fun x hx y hy he ↦ hin hx.2 hy.2
      (h _ hx.1.1 _ hy.1.1 hx.1.2 hy.1.2 he)⟩
  · have := p.comp_hasStrictFDerivAt hd
    rwa [proj_eq W p hp] at this
end Cayley
end Compact
end BMSZ.Analysis.OpenCell
