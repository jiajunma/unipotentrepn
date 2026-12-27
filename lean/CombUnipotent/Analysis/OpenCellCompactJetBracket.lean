import CombUnipotent.Analysis.OpenCellCompactJetProduct

/-! # Commuting compact derivatives past ambient infinitesimal operators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
namespace Derivative
variable {K E : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {σ : K →* (E →L[ℂ] E)} {P : Set (ℝ → K)}
  [TopologicalSpace K]
  [ContinuousSMul ℂ E]
  {A B : E →L[ℂ] E}
  {Y : Set (E →L[ℂ] E)}


theorem scalar_delta {c : ℝ → ℂ} (h : DifferentiableAt ℝ c 0) :
    Tendsto (delta c) atTop (𝓝 (deriv c 0)) := by
  have ht : Tendsto Closure.step atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_lim,Eventually.of_forall fun n ↦ (step_pos n).ne'⟩
  unfold delta
  simpa only [Function.comp_def,zero_add,smul_eq_mul,
      Complex.real_smul,Complex.ofReal_inv] using h.hasDerivAt.tendsto_slope_zero.comp ht

theorem scalar_times {c : ℝ → ℂ} {v : ℝ → E} {y : E}
    (h : DifferentiableAt ℝ c 0) (hv : Tendsto (delta v) atTop (𝓝 y)) :
    Tendsto (delta (fun t ↦ c t • v t)) atTop
      (𝓝 ((deriv c 0) • v 0 + c 0 • y)) := by
  refine (((scalar_delta h).smul_const (v 0)).add
    ((h.continuousAt.tendsto.comp step_lim).smul hv)).congr (fun n ↦ ?_)
  simp only [Function.comp_apply,delta,smul_eq_mul,← smul_smul,
    smul_comm (c (step n)) ((step n : ℂ)⁻¹),sub_smul,smul_sub]
  abel

theorem differential_sum {n : ℕ} (c : Fin n → ℝ → ℂ) (T : Fin n → E →L[ℂ] E)
    (hc : ∀ j, DifferentiableAt ℝ (c j) 0) {v : ℝ → E} {y : E}
    (hv : Tendsto (delta v) atTop (𝓝 y)) :
    Tendsto (delta (fun t ↦ ∑ j, c j t • T j (v t))) atTop
      (𝓝 ((∑ j, deriv (c j) 0 • T j (v 0)) + ∑ j, c j 0 • T j y)) := by
  have hi (j) : Tendsto (delta (fun t ↦ T j (v t))) atTop (𝓝 (T j y)) := by
    unfold delta
    simpa only [Function.comp_def,delta,map_smul,map_sub]
      using ((T j).continuous.tendsto _).comp hv
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin n))
    (fun j _ ↦ scalar_times (hc j) (hi j))
  rw [Finset.sum_add_distrib] at h
  refine h.congr (fun m ↦ ?_)
  simp only [delta,← Finset.sum_sub_distrib,Finset.smul_sum]

theorem apply_sum {n : ℕ} (s : Finset (Fin n)) (a : Fin n → ℂ) (T : Fin n → E →L[ℂ] E)
    (y : E) : (∑ j ∈ s, a j • T j) y = ∑ j ∈ s, a j • T j y := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,← ih]; rfl

theorem Change.commute [T2Space E] (h : Change σ P Y)
    (hz : ∀ p ∈ P, p 0 = 1) (hc : B ∈ generators σ P) (ha : A ∈ Y) :
    Order Y 1 (bracket B A) := by
  obtain ⟨p,hp,hB⟩ := hc
  obtain ⟨n,T,c,hT,hc,he⟩ := h _ ha
  let a := fun j ↦ deriv (c j ∘ p) 0
  have eq : bracket B A = ∑ j, a j • T j := by
    ext x
    rw [apply_sum]
    change B (A x) - A (B x) = _
    apply sub_eq_iff_eq_add.mpr
    have hh := differential_sum (fun j ↦ c j ∘ p) T (fun j ↦ (hc j).2 p hp) (hB x)
    have g (z : E) : σ 1 z = z := by rw [map_one]; rfl
    have e := he 1 (B x)
    simp only [g] at e
    simp only [Function.comp_apply,hz p hp,g,← e] at hh
    apply tendsto_nhds_unique (hB (A x))
    simpa only [← he] using hh
  rw [eq]
  exact .sum _ _ (fun j ↦ .smul _ (.generator (hT j)))


end Derivative

end Compact
end BMSZ.Analysis.OpenCell
