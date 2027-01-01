import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWComplex
import CombUnipotent.CountingProof.HOneWSymm

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Reversed complex pairing. -/
theorem complex_pairing_rev [Fintype W] {b : W} (hb : cs.IsLongest b) (y u : W) :
    columnDot (complexColumn cs u) (complexDual cs b y) = if y = u then (1 : ℂ) else 0 := by
  rw [columnDot_comm, complex_pairing cs hb u y]
  simp only [eq_comm]

end BMSZ.Counting.Hecke
