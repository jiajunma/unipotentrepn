import CombUnipotent.Analysis.OpenCellCompactCayleyFrame

/-! # Lifting germs through finite matrix kernels -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped Pointwise
namespace Cayley
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : Type*} [Monoid R] [TopologicalSpace R] {T : G →* R}

omit [TopologicalSpace R] in
theorem local_inj [T1Space G] (hk : {x | T x = 1}.Finite) :
    ∃ s ∈ 𝓝 (1:G), Set.InjOn T s := by
  let S := {x | T x = 1} \ {1}
  have hs : Sᶜ ∈ 𝓝 (1:G) := (hk.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  have ht : Tendsto (fun x : G × G ↦ x.1 / x.2) (𝓝 (1,1)) (𝓝 1) := by
    simpa using (show Continuous (fun x : G × G ↦ x.1 / x.2) by fun_prop).tendsto ((1:G),1)
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp
    (show {x : G × G | x.1 / x.2 ∈ Sᶜ} ∈ 𝓝 (1,1) from ht hs)
  refine ⟨u ∩ v,inter_mem hu hv,fun x hx y hy he ↦ ?_⟩
  by_contra hn
  have hxy : x / y ∉ S := h (show (x,y) ∈ u ×ˢ v from ⟨hx.1,hy.2⟩)
  apply hxy
  exact ⟨by change T (x/y) = 1; rw [div_eq_mul_inv,map_mul,he,← map_mul,mul_inv_cancel,map_one],
    fun h ↦ hn (div_eq_one.mp h)⟩

theorem near_image (ht : IsClosedMap T) {U : Set G} (hU : U ∈ 𝓝 (1:G)) :
    ∀ᶠ z in 𝓝 (1:R), z ∈ Set.range T → z ∈ T '' U := by
  obtain ⟨V,hV,h₁,h₂⟩ := mem_nhds_iff.mp hU
  let K := {x | T x = 1}
  have hc : IsClosed (T '' (V*K)ᶜ) := ht _ h₁.mul_right.isClosed_compl
  have hn : (1:R) ∉ T '' (V*K)ᶜ := by
    rintro ⟨x,hx,h⟩
    exact hx ⟨1,h₂,x,h,one_mul _⟩
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with z hz
  rintro ⟨x,rfl⟩
  have hx : x ∈ V*K := by
    by_contra h
    exact hz ⟨x,h,rfl⟩
  obtain ⟨u,hu,k,hk,rfl⟩ := hx
  exact ⟨u,hV hu,by rw [map_mul,show T k = 1 from hk,mul_one]⟩

theorem germ [T1Space G] (ht : IsClosedMap T) (hk : {x | T x = 1}.Finite)
    {E : Type*} [TopologicalSpace E] [Zero E]
    (f : E → R) (hf : Tendsto f (𝓝 0) (𝓝 1))
    (h : ∀ᶠ x in 𝓝 0, f x ∈ Set.range T) (h₀ : f 0 = 1) :
    ∃ u : E → G, u 0 = 1 ∧ ContinuousAt u 0 ∧ T ∘ u =ᶠ[𝓝 0] f := by
  obtain ⟨s,hs,hi⟩ := local_inj hk
  let u : E → G := fun x ↦ if h : f x ∈ T '' s then h.choose else 1
  have hu (x) (hx : f x ∈ T '' s) : u x ∈ s ∧ T (u x) = f x := by
    rw [show u x = hx.choose by unfold u; rw [dite_eq_left hx]]
    exact hx.choose_spec
  have h₁ : u 0 = 1 := by
    have h' := hu 0 ⟨1,mem_of_mem_nhds hs,by rw [h₀,map_one]⟩
    exact hi h'.1 (mem_of_mem_nhds hs) (by rw [h'.2,h₀,map_one])
  have hs' := h.mp (hf.eventually (near_image ht hs))
  refine ⟨u,h₁,?_,hs'.mono fun x hx ↦ (hu x hx).2⟩
  rw [ContinuousAt,h₁]
  apply tendsto_def.mpr
  intro v hv
  have hm := h.mp (hf.eventually (near_image ht (inter_mem hs hv)))
  filter_upwards [hs',hm] with x hx hk
  obtain ⟨z,hz,hz'⟩ := hk
  have h' := hu x hx
  have he : u x = z := hi h'.1 hz.1 (h'.2.trans hz'.symm)
  change u x ∈ v
  rw [he]
  exact hz.2

end Cayley
end Compact
end BMSZ.Analysis.OpenCell
