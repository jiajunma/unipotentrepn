import CombUnipotent.Theory.GoodIntegralPlaneTangent

/-! # Exponentiation in the parabolic tangent space -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Filter Topology
open scoped Classical

namespace Directional

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def preserving (L : Submodule ℝ E) : Submodule ℝ (E →L[ℝ] E) where
  carrier := {A | ∀ x ∈ L, A x ∈ L}
  zero_mem' _ _ := L.zero_mem
  add_mem' h k x hx := L.add_mem (h x hx) (k x hx)
  smul_mem' r _ h x hx := L.smul_mem r (h x hx)

theorem exp_mem {L : Submodule ℝ E} {A : E →L[ℝ] E}
    (h : A ∈ preserving L) (t : ℝ) :
    NormedSpace.exp (t • A) ∈ preserving L := by
  have := FiniteDimensional.completeSpace ℝ E
  intro x hx
  have hm (n : ℕ) : ((t • A) ^ n) x ∈ L := by
    induction n with
    | zero => rw [pow_zero]; exact hx
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply]
      exact L.smul_mem _ (h _ ih)
  have he := (ContinuousLinearMap.apply ℝ E x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  apply L.isClosed_of_finiteDimensional.mem_of_tendsto he.tendsto_sum_nat
  exact Eventually.of_forall (fun n ↦ L.sum_mem fun i _ ↦ L.smul_mem _ (hm i))

end Directional

end BMSZ.Theory.GoodIntegral
