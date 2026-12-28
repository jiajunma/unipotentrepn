import CombUnipotent.Theory.GoodIntegralSliceComplement

/-! # Differential of stabilizer times transverse coordinates -/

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
  {T : Submodule ℝ (D →L[ℝ] D)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : T → S} {u : V → G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℝ D] in
/-- In tangent coordinates the differential of multiplication is the
sum. The first factor lies in the stabilizer. -/
theorem derivative (e : (↥T × E) ≃L[ℝ] ↥V) (he : ∀ x, (e (x,0)).val = x.val)
    (hq : q 0 = 1) (hu : u 0 = 1)
    (dq : HasStrictFDerivAt (B.comp S.subtype ∘ q) T.subtypeL 0)
    (du : HasStrictFDerivAt (B ∘ u) V.subtypeL 0) :
    HasStrictFDerivAt (fun z : ↥T × E ↦ B ((q z.1).val * u (e (0,z.2))))
      (V.subtypeL.comp e.toContinuousLinearMap) 0 := by
  let l := ContinuousLinearMap.fst ℝ (↥T) E
  let r := (e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (↥T) E)).comp
    (ContinuousLinearMap.snd ℝ (↥T) E)
  have a := (show HasStrictFDerivAt (B.comp S.subtype ∘ q) T.subtypeL (l 0)
    by rw [map_zero]; exact dq).comp 0 l.hasStrictFDerivAt
  have b := (show HasStrictFDerivAt (B ∘ u) V.subtypeL (r 0)
    by rw [map_zero]; exact du).comp 0 r.hasStrictFDerivAt
  have hc := Diagonal.Forms.clm_product (N := ↥T × E) (W := D) _ _ _ _ a b
    (by simp only [Function.comp_apply,map_zero,hq,map_one])
    (by simp only [Function.comp_apply,map_zero,hu,map_one])
  simp only [map_mul]
  refine hc.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  change x.val + (e (0,y)).val = (e (x,y)).val
  rw [← he x,← Submodule.coe_add,← map_add]
  simp

end Slice

end BMSZ.Theory.GoodIntegral.Directional
