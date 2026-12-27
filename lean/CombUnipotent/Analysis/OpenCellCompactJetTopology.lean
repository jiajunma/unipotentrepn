import CombUnipotent.Analysis.OpenCellCompactJetWeight

/-! # Assembling the induced topology from compactly supported matrix tests -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
namespace Derivative
variable {K E U : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U]
  {σ : K →* (E →L[ℂ] E)} {P : Set (ℝ → K)}
  {ev : E →L[ℂ] U} {A B : E →L[ℂ] E}


theorem topology {I : Type*} {s : I → Seminorm ℂ E}
    (hs : WithSeminorms s) [IsTopologicalAddGroup U]
    (h : ∀ i, Bound ev σ P (fun x (_ : Unit) ↦ s i x)) :
    Jets ev σ P := by
  constructor
  intro p hp
  obtain ⟨S,c,_,hc⟩ := Seminorm.bound_of_continuous hs p hp
  obtain ⟨q,n,T,C,hq,hC,hT,hE⟩ := Bound.finite
    (F := fun i : S ↦ fun x (_ : Unit) ↦ s i x) (fun i ↦ h i)
  refine ⟨q,n,T,c*C,hq,mul_nonneg c.val_nonneg hC,hT,fun x r hr hx ↦ (hc x).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ c.val_nonneg
  exact Seminorm.finset_sup_apply_le (mul_nonneg hC hr)
    (fun i hi ↦ hE _ _ hr hx (⟨i,hi⟩,()))


end Derivative

end Compact
end BMSZ.Analysis.OpenCell
