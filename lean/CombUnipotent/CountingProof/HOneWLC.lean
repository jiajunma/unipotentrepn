import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Dot product against a linear combination. -/
theorem columnDot_linearCombination {I : Type} [Fintype I] (f : I → ℂ) (v : I → I → ℂ) (a : I → ℂ) :
    columnDot f (∑ i : I, a i • v i) = ∑ i : I, a i * columnDot f (v i) := by
  classical
  simp only [columnDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end BMSZ.Counting.Hecke
