import CombUnipotent.Analysis.NativeRallisSourceSquares

/-! # Power estimates for an algebraic operator on a seminormed space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polynomial

variable {E : Type} [AddCommGroup E] [Module ℂ E]

theorem top_power {T : Module.End ℂ E} {P : ℂ[X]} (hm : P.Monic)
    (h : aeval T P = 0) (q : Seminorm ℂ E) (x : E) (r : ℝ)
    (hr : ∀ i < P.natDegree, q ((T^i) x) ≤ r) :
    q ((T^P.natDegree) x) ≤ (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖) * r := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)]
  simp only [LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,map_neg_eq_map]
  grw [Finset.map_sum_le_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hr _ (Finset.mem_range.mp hi)) (norm_nonneg _)

theorem next_power {T : Module.End ℂ E} {P : ℂ[X]} (hm : P.Monic)
    (h : aeval T P = 0) (q : Seminorm ℂ E) (x : E) (r : ℝ) (h₀ : 0 ≤ r)
    (hr : ∀ i < P.natDegree, q ((T^i) x) ≤ r) (i : Fin P.natDegree) :
    q ((T^i.val) (T x)) ≤ (1 + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖) * r := by
  change q ((T^i.val * T) x) ≤ _
  rw [← pow_succ,add_mul,one_mul]
  rcases (show i.val+1 ≤ P.natDegree from i.isLt).eq_or_lt with he|hl
  · rw [he]
    exact (top_power hm h q x r hr).trans (le_add_of_nonneg_left h₀)
  exact (hr _ hl).trans (le_add_of_nonneg_right
    (mul_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) h₀))

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
