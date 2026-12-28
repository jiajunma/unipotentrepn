import CombUnipotent.Theory.GoodIntegralSchwartzMatrix

/-! # Uniform bounds for the translated matrix differential -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {a : E → K → G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The inverse matrix in a translated differential cancels the fixed
left factor. This gives a single continuous coefficient for all points
of the noncompact group at once. -/
theorem Word.velocity (ha : Word a) (hB : Continuous B) (l : A →L[ℝ] V) :
    ∃ Q : E → E →L[ℝ] C(K,V), ContDiff ℝ ∞ Q ∧ ∀ g k,
      ContDiff ℝ ∞ (fun x ↦ B (g⁻¹ * a x k)) ∧
      ∀ x y, Q x y k = l (B (g⁻¹ * a x k)⁻¹ *
        fderiv ℝ (fun t ↦ B (g⁻¹ * a t k)) x y) := by
  obtain ⟨m,hm,em⟩ := ha.matrix hB
  obtain ⟨n,hn,en⟩ := ha.inverse.matrix hB
  let L := l.compLeftContinuous ℝ K
  let mul := ContinuousLinearMap.mul ℝ C(K,A)
  let Q := fun x ↦ L.comp ((mul (n x)).comp (fderiv ℝ m x))
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.clm_comp
    ((mul.contDiff.comp hn).clm_comp (hm.fderiv_right (by simp)))
  refine ⟨Q,hQ,fun g k ↦ ?_⟩
  let b : C(K,A) →L[ℝ] A := ((ContinuousLinearMap.mul ℝ A) (B g⁻¹)).comp
    (ContinuousMap.evalCLM ℝ k)
  have eq : (fun t ↦ B (g⁻¹ * a t k)) = b ∘ m := by
    funext t
    change B (g⁻¹ * a t k) = B g⁻¹ * m t k
    rw [map_mul,em]
  rw [eq]
  refine ⟨b.contDiff.comp hm,fun x y ↦ ?_⟩
  rw [(b.hasFDerivAt.comp x ((hm.differentiable (by simp)) x).hasFDerivAt).fderiv]
  change l (n x k * (fderiv ℝ m x y) k) = l
    (B (g⁻¹ * a x k)⁻¹ * (B g⁻¹ * (fderiv ℝ m x y) k))
  rw [en,← mul_assoc,← map_mul,mul_inv_rev,inv_inv,mul_inv_cancel_right]

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
