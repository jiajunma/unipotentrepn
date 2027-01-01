import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Symmetry of the complex dot product. -/
theorem columnDot_comm {I : Type} [Fintype I] (f g : I → ℂ) :
    columnDot f g = columnDot g f := by
  unfold columnDot
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm (f i) (g i)

end BMSZ.Counting.Hecke
