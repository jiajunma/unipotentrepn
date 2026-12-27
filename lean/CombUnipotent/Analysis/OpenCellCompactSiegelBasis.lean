import CombUnipotent.Analysis.OpenCellCompactSiegelColumns

/-! # Change of basis for the parabolic representation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
variable {J V : Type*} [Group J] [TopologicalSpace J]
 [NormedAddCommGroup V] [NormedSpace ℝ V]
 {T : J →* (V →L[ℝ] V)} {P : Subgroup J}
 (e : (U × U) ≃ₗ[ℝ] V)

def conjugate (T : J →* (V →L[ℝ] V)) (P : Subgroup J) :
    P →* ((U × U) →L[ℝ] (U × U)) where
  toFun p := (e.toContinuousLinearEquiv.symm.arrowCongr e.toContinuousLinearEquiv.symm) (T p)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    change e.symm (T ((1:P):J) (e x)) = x
    rw [Subgroup.coe_one,map_one]
    exact e.symm_apply_apply _
  map_mul' p q := by
    apply ContinuousLinearMap.ext
    intro x
    change e.symm (T ((p*q:P):J) (e x)) = e.symm (T p (e (e.symm (T q (e x)))))
    rw [Subgroup.coe_mul,map_mul,e.apply_symm_apply]
    rfl

omit [TopologicalSpace J] in
theorem conjugate_apply (p : P) (x : U × U) :
    e (conjugate e T P p x) = T p (e x) := e.apply_symm_apply _

def realize (ht : IsProperMap T) (hc : IsClosed (P : Set J))
    (hf : ∀ p, D.preserving (conjugate e T P p))
    (hs : ∀ f, D.preserving f → ∃ p : P, ∀ x, T p (e x) = e (f x)) :
    D.Parabolic P where
  T := conjugate e T P
  proper := (e.toContinuousLinearEquiv.symm.arrowCongr
    e.toContinuousLinearEquiv.symm).toHomeomorph.isProperMap.comp
      (ht.comp hc.isClosedEmbedding_subtypeVal.isProperMap)
  image f := by
    constructor
    · rintro ⟨p,rfl⟩
      exact hf p
    · intro h
      obtain ⟨p,hp⟩ := hs f h
      refine ⟨p,ContinuousLinearMap.ext fun x ↦ e.injective ?_⟩
      rw [conjugate_apply,hp]

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
