import CombUnipotent.Analysis.IntegralCompareAdmits

/-! # Restriction of compact averages to closed invariant subspaces -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

open MeasureTheory QuotientDual StarExact
variable {X Y H K : Type*} [Group H] [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y]
  [TopologicalSpace Y] {i : K →* H} {t : H →* (X →L[ℂ] X)} {r : H →* (Y →L[ℂ] Y)}
  {dk : Measure K}

theorem Admits.dual (h : Admits dk i t) : SeparatingDual ℂ X := by
  have := h.group
  have := h.poly
  have := h.separated
  exact separating

variable [IsTopologicalAddGroup X]
theorem Admits.subspace (h : Admits dk i t) (U : Submodule ℂ X)
    (hc : IsClosed (U : Set X)) (hs : ∀ g x, x ∈ U → t g x ∈ U) :
    Admits dk i (restricted t U hs) := by
  have := h.poly
  have := h.separated
  refine ⟨inferInstance,inferInstance,inferInstance,?_,?_⟩
  · intro x
    exact (h.strong x.val).subtype_mk (fun k ↦ hs _ _ x.prop)
  intro κ hκ x
  obtain ⟨v,hv⟩ := h.average κ hκ x.val
  have hu : v ∈ U := by
    have := separating_quotient hc
    apply (Submodule.Quotient.mk_eq_zero U).mp
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have h₀ (g : H) : U.mkQL (t g x.val) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hs g _ x.prop)
    change L (U.mkQL v) = L 0
    simpa only [ContinuousLinearMap.comp_apply,h₀,map_zero,mul_zero,integral_zero]
      using hv (L.comp U.mkQL)
  refine ⟨⟨v,hu⟩,fun L ↦ ?_⟩
  obtain ⟨f,hf⟩ := StrongDual.exists_extension U L
  have he (g : H) : f (t g x.val) = L (restricted t U hs g x) := hf (restricted t U hs g x)
  exact (hf ⟨v,hu⟩).symm.trans (by simpa only [he] using hv f)

end BMSZ.Analysis.SectionTen.Moment.Layers
