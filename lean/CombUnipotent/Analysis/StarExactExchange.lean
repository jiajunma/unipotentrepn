import CombUnipotent.Analysis.StarExactComparison

/-!
# Interchanging the two spaces of Hausdorff coinvariants

For each k−2 summand both constructions start with the same tensor
space. Only the two first-stage quotient presentations are inputs.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open Topology

variable {E U W G H : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul ℂ E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousConstSMul ℂ U]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℂ W]

theorem relations_closed (a : H → E →L[ℂ] E) : IsClosed (relations a : Set E) :=
  Submodule.isClosed_topologicalClosure _

theorem relations_le_ker {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (a : H → E →L[ℂ] E) (f : E →ₗ[ℂ] Z) (hc : IsClosed (f.ker : Set E))
    (hi : ∀ h x, f (a h x) = f x) : relations a ≤ f.ker := by
  apply Submodule.topologicalClosure_minimal _ _ hc
  rw [Submodule.span_le]
  rintro _ ⟨g,x,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,hi,sub_self]

/-- The quotient map is open, and the first kernel is exactly the
closed span of the differences. -/
structure Stage (a : H → E →L[ℂ] E) (b : G → E →L[ℂ] E)
    (q : E →L[ℂ] U) (r : G → U →L[ℂ] U) : Prop where
  onto : Function.Surjective q
  opens : IsOpenMap q
  ker : q.toLinearMap.ker = relations a
  intertwines : ∀ g x, q (b g x) = r g (q x)

variable {a : H → E →L[ℂ] E} {b : G → E →L[ℂ] E}
  {q : E →L[ℂ] U} {r : G → U →L[ℂ] U} {p : E →L[ℂ] W} {s : H → W →L[ℂ] W}

theorem Stage.factor (d : Stage a b q r) (e : Stage b a p s) :
    ∃ f : (U ⧸ relations r) →L[ℂ] (W ⧸ relations s),
      ∀ x, f ((relations r).mkQ (q x)) = (relations s).mkQ (p x) := by
  let t := (relations s).mkQ.comp p.toLinearMap
  have hc : IsClosed (t.ker : Set E) := by
    have he : (t.ker : Set E) = p ⁻¹' (relations s : Set W) := by
      ext x
      exact Submodule.Quotient.mk_eq_zero _
    rw [he]
    exact (relations_closed _).preimage p.continuous
  have hk : q.toLinearMap.ker ≤ t.ker := by
    rw [d.ker]
    apply relations_le_ker a t hc
    intro h x
    have hv : s h (p x) - p x ∈ relations s :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h,p x,rfl⟩)
    have hz : (relations s).mkQ (s h (p x) - p x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hv
    rw [map_sub,sub_eq_zero] at hz
    change (relations s).mkQ (p (a h x)) = _
    rw [e.intertwines]
    exact hz
  obtain ⟨u,_,_,hu⟩ := through_open q.toLinearMap t q.continuous d.onto d.opens
    ((relations s).continuous_mkQ.comp p.continuous)
    ((relations s).mkQ_surjective.comp e.onto) ((relations s).isOpenMap_mkQ.comp e.opens) hk
  have huc : IsClosed (u.toLinearMap.ker : Set U) := by
    rw [← (d.opens.isQuotientMap q.continuous d.onto).isClosed_preimage]
    have he : q ⁻¹' (u.toLinearMap.ker : Set U) = (t.ker : Set E) := by
      ext x
      change u (q.toLinearMap x) = 0 ↔ t x = 0
      rw [hu]
    rw [he]
    exact hc
  have hker : relations r ≤ u.toLinearMap.ker := by
    apply relations_le_ker r _ huc
    intro g y
    obtain ⟨x,rfl⟩ := d.onto y
    have hv : b g x - x ∈ relations b :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,x,rfl⟩)
    have hp : p.toLinearMap (b g x - x) = 0 := LinearMap.mem_ker.mp (e.ker.symm ▸ hv)
    rw [map_sub,sub_eq_zero] at hp
    rw [← d.intertwines]
    change u (q.toLinearMap (b g x)) = u (q.toLinearMap x)
    rw [hu,hu]
    exact congrArg (relations s).mkQ hp
  exact ⟨(relations r).liftQL u hker,fun x ↦ hu x⟩

/-- The order of coinvariants can be reversed, with both maps determined
on the common tensor space. -/
theorem exchange (d : Stage a b q r) (e : Stage b a p s) :
    ∃ f : (U ⧸ relations r) ≃L[ℂ] (W ⧸ relations s),
      ∀ x, f ((relations r).mkQ (q x)) = (relations s).mkQ (p x) := by
  obtain ⟨f,hf⟩ := d.factor e
  obtain ⟨g,hg⟩ := e.factor d
  have hl : Function.LeftInverse g f := by
    intro z
    obtain ⟨x,rfl⟩ := (relations r).mkQ_surjective z
    obtain ⟨x,rfl⟩ := d.onto x
    rw [hf,hg]
  have hr : Function.RightInverse g f := by
    intro z
    obtain ⟨x,rfl⟩ := (relations s).mkQ_surjective z
    obtain ⟨x,rfl⟩ := e.onto x
    rw [hg,hf]
  exact ⟨⟨LinearEquiv.ofLinearMap f.toLinearMap g.toLinearMap
    (LinearMap.ext hr) (LinearMap.ext hl),f.continuous,g.continuous⟩,hf⟩

end BMSZ.Analysis.StarExact
