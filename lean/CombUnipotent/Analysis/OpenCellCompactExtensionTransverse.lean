import CombUnipotent.Analysis.OpenCellCompactExtensionDerived

/-! # From a transverse tangent frame to a common factorization for the two characters -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {B : H →* (D →L[ℝ] D)} {T : J →* ((U × D) →L[ℝ] (U × D))}
  {P : Subgroup J} {b : H →* J} {c : P →* ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem matrix_inverse (hB : Continuous B) {γ : ℝ → H}
    (hγ : γ 0 = 1) (hc : ContinuousAt γ 0) {Y : D →L[ℝ] D}
    (hd : HasDerivAt (B ∘ γ) Y 0) : HasDerivAt (fun t ↦ B (γ t)⁻¹) (-Y) 0 := by
  have hl : Tendsto (fun x ↦ B (γ x)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def,Pi.inv_apply,hγ,inv_one,map_one] using
      (hB.continuousAt.comp hc.inv).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hs := hd.tendsto_slope_zero.neg.mul hl
  rw [mul_one] at hs
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hs.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply,zero_add,hγ,inv_one,map_one,smul_mul_assoc,sub_mul,
    ← map_mul,mul_inv_cancel,map_one,one_mul,← smul_neg,neg_sub]

/-- The projected tangent sum of the two families of curves has full rank,
in linear coordinates separating points near the identity. -/
structure Transverse (b : H →* J) (P : Subgroup J) (T : J →* ((U × D) →L[ℝ] (U × D)))
    (B : H →* (D →L[ℝ] D)) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  left : E → P
  right : E → H
  left_zero : left 0 = 1
  right_zero : right 0 = 1
  left_cont : ContinuousAt left 0
  right_cont : ContinuousAt right 0
  right_diff : DifferentiableAt ℝ (B ∘ right) 0
  frame : MatrixFrame T (fun z ↦ (left z : J)*b (right z))

def Transverse.splitting [CompleteSpace E] (S : Transverse b P T B E)
    (hT : Continuous T) (hB : Continuous B) (hb : Continuous b)
    (hc : DifferentiableAt ℝ (c ∘ S.left) 0) : Splitting b c T B := by
  have hu : ContinuousAt (fun z ↦ (S.left z : J)*b (S.right z)) 0 :=
    (continuous_subtypeVal.continuousAt.comp S.left_cont).mul
      (hb.continuousAt.comp S.right_cont)
  have h0 : (S.left 0 : J)*b (S.right 0) = 1 := by
    rw [S.left_zero,S.right_zero,map_one,mul_one]; rfl
  let W := S.frame.inverse hT.continuousAt hu h0
  let v := Classical.choose W
  obtain ⟨hv,hv',hr,hd⟩ := Classical.choose_spec W
  change v 1 = 0 at hv
  let L := S.frame.rank.symm.toLinearEquiv.toLinearMap.comp S.frame.proj.toLinearMap
  have hy : ContinuousAt (S.right ∘ v) 1 :=
    (show ContinuousAt S.right (v 1) from hv.symm ▸ S.right_cont).comp hv'
  have hz : (S.right ∘ v) 1 = 1 := by rw [Function.comp_apply,hv,S.right_zero]
  refine ⟨S.left ∘ v,S.right ∘ v,hr.mono (fun _ h ↦ h.symm),
    by rw [Function.comp_apply,hv,S.left_zero],hz,hy,
    (fderiv ℝ (c ∘ S.left) 0).toLinearMap.comp L,
    (fderiv ℝ (B ∘ S.right) 0).toLinearMap.comp L,?_⟩
  intro γ Y hγ hγ' hγ''
  have h₀ : (v ∘ γ) 0 = 0 := by rw [Function.comp_apply,hγ,hv]
  have hd' : HasDerivAt (v ∘ γ) (L Y) 0 := hd γ Y hγ hγ''
  have hm := (show HasFDerivAt (B ∘ S.right) (fderiv ℝ (B ∘ S.right) 0) ((v ∘ γ) 0)
    by rw [h₀]; exact S.right_diff.hasFDerivAt).comp_hasDerivAt 0 hd'
  refine ⟨?_,hm,matrix_inverse (γ := (S.right ∘ v) ∘ γ) hB ?_ ?_ hm⟩
  · exact (show HasFDerivAt (c ∘ S.left) (fderiv ℝ (c ∘ S.left) 0) ((v ∘ γ) 0)
      by rw [h₀]; exact hc.hasFDerivAt).comp_hasDerivAt 0 hd'
  · rw [Function.comp_apply,hγ,hz]
  · exact (show ContinuousAt (S.right ∘ v) (γ 0) from hγ.symm ▸ hy).comp hγ'

end Extension
end Compact
end BMSZ.Analysis.OpenCell
