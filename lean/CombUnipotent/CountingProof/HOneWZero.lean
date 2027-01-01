import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Pairing with the zero vector. -/
theorem columnDot_zero {I : Type} [Fintype I] (f : I → ℂ) : columnDot f 0 = 0 := by
  simp only [columnDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

end BMSZ.Counting.Hecke
