import CombUnipotent.Analysis.OpenCellClosure

/-! # Weak C² curves have convergent strong differences -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [UniformSpace U]
  [IsUniformAddGroup U] [PolynormableSpace ℂ U] [CompleteSpace U]

def delta (f : ℝ → U) (n : ℕ) : U := (step n : ℂ)⁻¹ • (f (step n) - f 0)

omit [IsUniformAddGroup U] [PolynormableSpace ℂ U] [CompleteSpace U] in
theorem delta_weak {f : ℝ → U} (h : ∀ L : U →L[ℂ] ℂ, ContDiff ℝ 2 (L ∘ f))
    (L : U →L[ℂ] ℂ) : ∃ C : ℝ, ∀ z : ℕ × ℕ,
      ‖L ((↑(step z.1 + step z.2) : ℂ)⁻¹ • (delta f z.1 - delta f z.2))‖ ≤ C := by
  obtain ⟨C,hC⟩ := scalar_estimate (h L)
  refine ⟨C,fun ⟨n,m⟩ ↦ ?_⟩
  have hp := add_pos (step_pos n) (step_pos m)
  dsimp only
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
    inv_mul_le_iff₀ hp,map_sub]
  have he (k) : ‖L (delta f k) - deriv (L ∘ f) 0‖ ≤ C * step k := by
    rw [delta,map_smul,map_sub,smul_eq_mul]
    exact hC k
  rw [mul_comm, mul_add]
  rw [← dist_eq_norm]
  simpa only [dist_eq_norm] using
    (dist_triangle_right (L (delta f n)) (L (delta f m)) (deriv (L ∘ f) 0)).trans
      (by rw [dist_eq_norm,dist_eq_norm]; exact add_le_add (he n) (he m))

omit [CompleteSpace U] in
theorem delta_cauchy {f : ℝ → U} (h : ∀ L : U →L[ℂ] ℂ, ContDiff ℝ 2 (L ∘ f)) :
    CauchySeq (delta f) := by
  rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,tendsto_comap_iff,
    (PolynormableSpace.withSeminorms ℂ U).tendsto_nhds]
  rintro ⟨p,hp⟩ ε hε
  obtain ⟨C,hC⟩ := Kernel.weak_bound _ (delta_weak h) p hp
  rw [← prod_atTop_atTop_eq]
  have ht : Tendsto (fun z : ℕ × ℕ ↦ (step z.1 + step z.2) * C) (atTop ×ˢ atTop) (𝓝 0) :=
    by simpa using ((step_lim.comp tendsto_fst).add (step_lim.comp tendsto_snd)).mul_const C
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with z hz
  have he := hC z
  have h₀ := add_pos (step_pos z.1) (step_pos z.2)
  rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h₀.le,
    inv_mul_le_iff₀ h₀] at he
  simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,sub_zero]
  exact he.trans_lt hz

theorem delta_limit {f : ℝ → U} (h : ∀ L : U →L[ℂ] ℂ, ContDiff ℝ 2 (L ∘ f)) :
    ∃ v, Tendsto (delta f) atTop (𝓝 v) :=
  cauchySeq_tendsto_of_complete (delta_cauchy h)

end Closure
end BMSZ.Analysis.OpenCell
