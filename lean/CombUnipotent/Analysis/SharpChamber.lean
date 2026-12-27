import CombUnipotent.Analysis.SharpDamping

/-! # Translation on the whole positive chamber -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

open Finset

variable {S : Signature} {x y : Coord S.rank}

theorem ordered_add (hx : x ∈ ordered S) (hy : y ∈ ordered S) : x + y ∈ ordered S :=
  ⟨fun _ _ h ↦ add_le_add (hx.1 h) (hy.1 h),fun i ↦ add_nonneg (hx.2 i) (hy.2 i)⟩

theorem root_nonneg (hx : x ∈ ordered S) (a : S.Positive) : 0 ≤ S.rootVal x a := by
  rcases a with ⟨i, (⟨j, (_|_), k⟩ | k | k)⟩
  · exact sub_nonneg.mpr (hx.1 (mem_Ioi.mp j.property).le)
  · exact add_nonneg (hx.2 _) (hx.2 _)
  · exact hx.2 _
  · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hx.2 i)

theorem jac_add (x : Coord S.rank) (hy : y ∈ ordered S) : jac S x ≤ jac S (x+y) := by
  by_cases hx : x ∈ ordered S
  · rw [jac,Set.indicator_of_mem hx,Set.indicator_of_mem (ordered_add hx hy),
      ← S.prod_rootVal,← S.prod_rootVal]
    refine prod_le_prod₀ (fun a _ ↦ factor_nonneg (root_nonneg hx a)) fun a _ ↦ ?_
    apply factor_mono.monotone
    rw [← S.rootLin_apply,← S.rootLin_apply,map_add]
    exact le_add_of_nonneg_right (root_nonneg hy a)
  · rw [show jac S x = 0 from Set.indicator_of_notMem hx _]
    exact jac_nonneg _ _

theorem jac_pos (hx : x ∈ ordered S \ walls S) : 0 < jac S x := by
  refine lt_of_le_of_ne (jac_nonneg _ _) (Ne.symm ?_)
  rw [jac,Set.indicator_of_mem hx.1,product_eq]
  exact div_ne_zero (root_ne S hx.2) (exp_ne_zero _)

theorem jac_zero (hx : x ∉ ordered S) : jac S x = 0 :=
  Set.indicator_of_notMem hx _

end BMSZ.Analysis.Sharp
