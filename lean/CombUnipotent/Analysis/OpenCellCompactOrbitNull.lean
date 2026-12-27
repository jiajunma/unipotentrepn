import CombUnipotent.Analysis.OpenCellCompactOrbitZero

/-! # The open orbit is conull once it meets every compact component -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped Pointwise
namespace ZeroSet
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K}
  {f : K → ℂ} {V : Submodule ℂ (K → ℂ)}

/-- Translation stability of a space of compact coefficients. -/
def stabilizer (V : Submodule ℂ (K → ℂ)) : Subgroup K where
  carrier := {a | ∀ f : K → ℂ, f ∈ V ↔ (fun x ↦ f (x*a)) ∈ V}
  one_mem' := by intro f; simp
  mul_mem' := by
    intro a b ha hb f
    simpa only [mul_assoc] using (hb f).trans (ha (fun x ↦ f (x*b)))
  inv_mem' := by
    intro a ha f
    simpa only [mul_inv_cancel_right] using (ha (fun x ↦ f (x*a⁻¹))).symm

variable [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  [IsFiniteMeasure dk] [dk.IsMulLeftInvariant]

theorem eventually_translated (hc : Continuous f)
    (hv : V ≤ Kernels.span f) (hn : dk (zeros V) ≠ 0)
    (hm : ∀ W, V ≤ W → W ≤ Kernels.span f → dk (zeros W) ≠ 0 → W = V) :
    ∀ᶠ t in 𝓝 (1 : K), ∀ g ∈ V, (fun x ↦ g (x*t)) ∈ V := by
  have hs := closed hc hv
  filter_upwards [eventually_nhds_one_measure_smul_sdiff_lt (μ := dk) hs.isCompact hs hn] with t ht
  have hp : dk ((t • zeros V) ∩ zeros V) ≠ 0 := by
    intro h
    have e := measure_inter_add_sdiff (μ := dk) (t • zeros V) hs.measurableSet
    rw [h,zero_add,measure_smul] at e
    exact ht.ne e
  intro g hg
  let r := fun x ↦ g (x*t)
  have hr : V ⊔ ℂ ∙ r ≤ Kernels.span f := sup_le hv
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (translate hv g hg t)))
  have h : (t • zeros V) ∩ zeros V ⊆ zeros (V ⊔ ℂ ∙ r) := by
    rintro x ⟨⟨y,hy,rfl⟩,hx⟩ u hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hb
    change a (t*y)⁻¹ + z • g ((t*y)⁻¹*t) = 0
    change t*y ∈ zeros V at hx
    rw [hx _ ha,mul_inv_rev,inv_mul_cancel_right,hy _ hg,smul_zero,zero_add]
  have e := hm _ le_sup_left hr (fun h' ↦ hp (measure_mono_null h h'))
  exact (show ℂ ∙ r ≤ V from e ▸ (le_sup_right : ℂ ∙ r ≤ V ⊔ ℂ ∙ r))
    (Submodule.mem_span_singleton_self _)

theorem component (hc : Continuous f) (hf : FiniteKernel f)
    (hn : dk {x | f x⁻¹ = 0} ≠ 0) :
    ∃ k, ∀ t ∈ connectedComponent (1 : K), f (k⁻¹*t) = 0 := by
  obtain ⟨V,hf,hv,hz,hm⟩ := maximal hf hn
  have ht := eventually_translated hc hv hz hm
  have h₀ : (stabilizer V : Set K) ∈ 𝓝 (1 : K) := by
    have hi : Tendsto (fun t : K ↦ t⁻¹) (𝓝 1) (𝓝 1) :=
      by simpa using (continuous_inv.tendsto (1 : K))
    filter_upwards [ht,hi.eventually ht] with t h₁ h₂
    intro g
    exact ⟨h₁ g,fun h ↦ by simpa using h₂ _ h⟩
  have ho := (stabilizer V).isOpen_of_mem_nhds h₀
  have hh : IsClopen (stabilizer V : Set K) := ⟨(stabilizer V).isClosed_of_isOpen ho,ho⟩
  obtain ⟨k,hk⟩ := nonempty_of_measure_ne_zero hz
  exact ⟨k,fun t ht ↦ hk _ ((show t ∈ stabilizer V from
    hh.connectedComponent_subset (stabilizer V).one_mem ht) f |>.mp hf)⟩

theorem conull (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulLeftInvariant]
    (hc : Continuous f) (hf : FiniteKernel f)
    (hm : ∀ k, ∃ t ∈ connectedComponent (1 : K), f (k⁻¹*t) ≠ 0) :
    ∀ᵐ k ∂dk, f k⁻¹ ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq,not_not]
  by_contra hn
  obtain ⟨k,hk⟩ := component hc hf hn
  obtain ⟨t,ht,h⟩ := hm k
  exact h (hk t ht)

end ZeroSet

end Compact
end BMSZ.Analysis.OpenCell
