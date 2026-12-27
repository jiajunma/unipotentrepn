import CombUnipotent.Analysis.StarCompactCoker

/-! # Strict exactness with an equivariant quotient of the third term -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {D X Y P : Type*}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
  {t : D → X →L[ℂ] X} {t' : D → Y →L[ℂ] Y} {r : D → P →L[ℂ] P}

/-- An exact sequence with its actual cokernel, and an equivariant
open surjection onto that cokernel from the proposed source. -/
def ThirdQuotient (t : D → X →L[ℂ] X) (t' : D → Y →L[ℂ] Y) (r : D → P →L[ℂ] P) :=
  ∃ (d : X →L[ℂ] Y) (hd : ∀ k x, d (t k x) = t' k (d x)),
    IsClosedEmbedding d ∧ Function.Exact d d.range.mkQL ∧
    Function.Surjective d.range.mkQL ∧ IsOpenMap d.range.mkQL ∧
    (∀ k y, d.range.mkQ (t' k y) = cokAction hd k (d.range.mkQ y)) ∧
    ∃ L : P →L[ℂ] Cokernel d, Function.Surjective L ∧ IsOpenMap L ∧
      ∀ k z, L (r k z) = cokAction hd k (L z)

theorem ThirdQuotient.change (h : ThirdQuotient t t' r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {s : D → V →L[ℂ] V} (e : P ≃L[ℂ] V) (he : ∀ k z, e (r k z) = s k (e z)) :
    ThirdQuotient t t' s := by
  obtain ⟨d,hd,hi,hk,hs,ho,hq,L,hL,oL,he'⟩ := h
  refine ⟨d,hd,hi,hk,hs,ho,hq,L.comp e.symm.toContinuousLinearMap,hL.comp e.symm.surjective,
    oL.comp e.symm.isOpenMap,fun k z ↦ ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective z
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,← he,e.symm_apply_apply,he']
end BMSZ.Analysis.StarExact
