import CombUnipotent.Theory.MixedParameterRowAlign

/-! # The positive diagonal entry in the real or quaternionic reduction -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [Fintype ι]
    {R : Type} [NormedDivisionRing R] [StarRing R] [NormedAlgebra ℝ R]
    (hs : ∀ x : R, x * star x = algebraMap ℝ R (‖x‖ ^ 2))

include hs

theorem length_formula (v : ι → R) :
    scalar v v = algebraMap ℝ R (∑ i, ‖v i‖ ^ 2) := by
  simp only [scalar,hs,map_sum]

theorem definite (v : ι → R) (h : scalar v v = 0) : v = 0 := by
  rw [length_formula hs] at h
  have he : ∑ i, ‖v i‖ ^ 2 = 0 :=
    (algebraMap ℝ R).injective (h.trans (map_zero _).symm)
  ext i
  have hi := Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [he] at hi
  exact norm_eq_zero.mp (by nlinarith)

theorem pivot (v : ι → R) (hv : v ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ scalar v v = algebraMap ℝ R r * star (algebraMap ℝ R r) := by
  let c := ∑ i, ‖v i‖ ^ 2
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hz : c ≠ 0 := by
    intro e
    apply hv
    exact definite hs _ ((length_formula hs v).trans (by rw [show ∑ i, ‖v i‖ ^ 2 = 0 from e,map_zero]))
  refine ⟨Real.sqrt c,(Real.sqrt_pos_of_pos (lt_of_le_of_ne hc (Ne.symm hz))).ne',?_⟩
  rw [length_formula hs,hs,norm_algebraMap',Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg c),
    Real.sq_sqrt hc]

end Reduction
end BMSZ.Theory.MixedParameter.Segment
