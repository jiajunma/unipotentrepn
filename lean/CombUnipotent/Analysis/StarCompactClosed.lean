import CombUnipotent.Analysis.StarCompactRange

/-! # Closed image from Schwartz generation in closed subrepresentations -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {H U W Z : Type*} [Group H] [MeasurableSpace H]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {π : H → U →L[ℂ] U} {ρ : H → Z →L[ℂ] Z} {C : Pairing W Z}
  {K : Type*} [Group K] {i : K →* H} {dg : Measure H} {test : Set (H → ℂ)}

/-- A formulation of generation in the ambient space using only weak
integrals, with the group and the choice of kernels fixed. -/
def GeneratesClosed (dg : Measure H) (test : Set (H → ℂ)) (i : K → H)
    (τ : H → W →L[ℂ] W) : Prop :=
  ∀ S : Submodule ℂ W, IsClosed (S : Set W) →
    (∀ g w, w ∈ S → τ g w ∈ S) →
    ∀ w ∈ S, ∃ (n : ℕ) (f : Fin n → H → ℂ) (v : Fin n → W),
      (∀ a, f a ∈ test) ∧ (∀ a, v a ∈ S ∧ FiniteOrbit i τ (v a)) ∧
      ∀ L : W →L[ℂ] ℂ, L w = ∑ a, ∫ g, f a g * L (τ g (v a)) ∂dg

variable [IsTopologicalAddGroup W] [ContinuousConstSMul ℂ W]
  {τ : H →* (W →L[ℂ] W)}

theorem closed_of_finite
    (c : QuotientDual.Paired τ ρ C) (ha : Accepts dg id π test)
    (hg : GeneratesClosed dg test i τ)
    {f : U →L[ℂ] W} (he : ∀ h x, f (π h x) = τ h (f x))
    (hf : ∀ w, w ∈ closure (Set.range f) → FiniteOrbit i τ w → w ∈ Set.range f) :
    IsClosed (Set.range f) := by
  let S := (LinearMap.range f.toLinearMap).topologicalClosure
  have hs (g : H) (w : W) (hw : w ∈ S) : τ g w ∈ S := by
    have hh : Set.MapsTo (τ g) (Set.range f) (Set.range f) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_,he g x⟩
    exact hh.closure (τ g).continuous hw
  apply isClosed_of_closure_subset
  intro w hw
  obtain ⟨n,k,v,hk,hv,h⟩ := hg S (LinearMap.range f.toLinearMap).isClosed_topologicalClosure hs w hw
  choose u hu using fun a ↦ hf (v a) (hv a).1 (hv a).2
  choose x hx using fun a ↦ ha (k a) (hk a) (u a)
  refine ⟨∑ a, x a,sub_eq_zero.mp (c.left _ fun z ↦ ?_)⟩
  let L : W →L[ℂ] ℂ := ⟨C.flip z,c.continuous.comp (continuous_id.prodMk continuous_const)⟩
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  change (L.comp f) (∑ a, x a) = L w
  rw [map_sum,h]
  apply Finset.sum_congr rfl
  intro a _
  rw [hx]
  simp only [ContinuousLinearMap.comp_apply,id_eq,he,hu]

variable [TopologicalSpace K] [MeasurableSpace K] [CompactSpace K] [OpensMeasurableSpace K]
  [MeasurableInv K] [ContinuousInv K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]

theorem closed_images
    (c : CompactSource dk i τ ρ C)
    (hk : Accepts dk (fun k ↦ (i k)⁻¹) π {κ | Continuous κ})
    (ha : Accepts dg id π test) (hg : GeneratesClosed dg test i τ) :
    ClosedImages π τ := by
  intro f he
  apply closed_of_finite c.paired ha hg he
  intro w hw hf
  have h : Continuous fun k ↦ τ (i k) w := by
    simpa only [Function.comp_def,map_inv,inv_inv] using (c.inverse w).comp continuous_inv
  exact reproduced_mem_range c.paired c.finite hk c.weak he hw
    (reproduced_inverse (finite_reproduced dk i τ w h hf))
end BMSZ.Analysis.StarExact
