import CombUnipotent.Analysis.OpenCellCompactTopology

/-! # Uniform transfer of fibre differentials to compact right derivatives -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
variable {K E U Q : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {σ : K →* (E →L[ℂ] E)} {P : Set (ℝ → K)}
  {ev : E →L[ℂ] U} {A B : U →L[ℂ] U}

/-- The coefficients of each fibre differential operator in terms of
right derivatives can depend on the flag representative. -/
def Transfer (ev : E →L[ℂ] U) (σ : K →* (E →L[ℂ] E)) (P : Set (ℝ → K))
    (R : U →L[ℂ] U) : Prop :=
  ∃ (n : ℕ) (T : Fin n → E →L[ℂ] E) (C : ℝ), 0 ≤ C ∧ (∀ i, Word σ P (T i)) ∧
    ∀ k, ∃ b : Fin n → ℂ, (∑ i, ‖b i‖) ≤ C ∧
      ∀ x, R (ev (σ k x)) = ∑ i, b i • ev (σ k (T i x))

omit [IsUniformAddGroup U] in
theorem Transfer.identity : Transfer ev σ P (.id ℂ U) := by
  refine ⟨1,fun _ ↦ .id ℂ E,1,zero_le_one,fun _ ↦ .identity,fun k ↦ ?_⟩
  exact ⟨fun _ ↦ 1,by simp,fun _ ↦ by simp⟩

omit [IsUniformAddGroup U] in
theorem Transfer.comp (hA : Transfer ev σ P A) (hB : Transfer ev σ P B) :
    Transfer ev σ P (A.comp B) := by
  obtain ⟨n,T,C,hc,ht,h⟩ := hA
  obtain ⟨m,R,D,hd,hr,h'⟩ := hB
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  refine ⟨m*n,fun i ↦ (T (e.symm i).2).comp (R (e.symm i).1),
    D*C,mul_nonneg hd hc,fun i ↦ (ht _).comp (hr _),fun k ↦ ?_⟩
  obtain ⟨b,hb,he⟩ := h k
  obtain ⟨a,ha,hf⟩ := h' k
  refine ⟨fun i ↦ a (e.symm i).1 * b (e.symm i).2,?_,fun x ↦ ?_⟩
  · rw [← e.sum_comp,Fintype.sum_prod_type]
    simp only [e.symm_apply_apply,norm_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul ha hb (by positivity) hd
  · rw [← e.sum_comp,Fintype.sum_prod_type,ContinuousLinearMap.comp_apply,hf,map_sum]
    simp only [e.symm_apply_apply,map_smul,he,Finset.smul_sum,smul_smul,
      ContinuousLinearMap.comp_apply]

omit [IsUniformAddGroup U] in
theorem transfer_words {L : Type*} {S : L → U →L[ℂ] U} {Y : Set (ℝ → L)}
    (h : ∀ p ∈ Y, ∀ R : U →L[ℂ] U,
      (∀ u, Tendsto (delta fun t ↦ S (p t) u) atTop (𝓝 (R u))) → Transfer ev σ P R)
    (hA : Word S Y A) : Transfer ev σ P A := by
  induction hA with
  | identity => exact .identity
  | derivative hp hd => exact h _ hp _ hd
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂

end Compact
end BMSZ.Analysis.OpenCell
