import CombUnipotent.Theory.GoodIntegralSliceDerivative
import CombUnipotent.Theory.GoodIntegralSliceInverse

/-! # Frames compatible with the stabilizer -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {B : G →* (D →L[ℝ] D)} {S : Subgroup G} {V : Submodule ℝ (D →L[ℝ] D)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Cayley

theorem Model.frame (m : Model B V) (e : E ≃L[ℝ] ↥V) {u : E → G}
    (hd : HasStrictFDerivAt (B ∘ u) (V.subtypeL.comp e.toContinuousLinearMap) 0) :
    Nonempty (Extension.MatrixFrame B u) := by
  obtain ⟨p,hp⟩ := projection V
  obtain ⟨U,hU,h⟩ := proj_inj V p hp
  obtain ⟨s,hs,hin⟩ := local_inj m.finite
  let a := e.symm.toContinuousLinearMap.comp p
  refine ⟨⟨a,ContinuousLinearEquiv.refl ℝ E,?_,?_⟩⟩
  · have ht : Tendsto B (𝓝 1) (𝓝 1) := by simpa using m.proper.continuous.tendsto 1
    refine ⟨_,inter_mem (inter_mem (ht hU) m.near) hs,fun x hx y hy he ↦ ?_⟩
    exact hin hx.2 hy.2
      (h _ hx.1.1 _ hy.1.1 hx.1.2 hy.1.2 (e.symm.injective he))
  · refine (a.comp_hasStrictFDerivAt hd).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun x ↦ show e.symm (p (e x).val) = x from
      (congrArg e.symm (hp _)).trans (e.symm_apply_apply x)

end Slice

end BMSZ.Theory.GoodIntegral.Directional
