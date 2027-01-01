import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWCoord
import CombUnipotent.CountingProof.HOneWZero

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Biorthogonality implies independence. -/
theorem columnDot_independent {I : Type} [Fintype I] (u v : I → I → ℂ) (h : ∀ i j, columnDot (u i) (v j) = if j = i then (1 : ℂ) else 0) : LinearIndependent ℂ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  rw [← columnDot_of_dual u v h a i, ha, columnDot_zero]

end BMSZ.Counting.Hecke
