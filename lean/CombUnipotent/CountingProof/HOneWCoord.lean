import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWLC

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A biorthogonal family reads linear combinations. -/
theorem columnDot_of_dual {I : Type} [Fintype I] (u v : I → I → ℂ)
    (h : ∀ i j, columnDot (u i) (v j) = if j = i then (1 : ℂ) else 0)
    (a : I → ℂ) (i : I) :
    columnDot (u i) (∑ j : I, a j • v j) = a i := by
  rw [columnDot_linearCombination (u i) v a, Finset.sum_eq_single i]
  · rw [h i i, if_pos rfl, mul_one]
  · intro j _ hji
    rw [h i j, if_neg hji, mul_zero]
  · intro hi
    simp at hi

end BMSZ.Counting.Hecke
