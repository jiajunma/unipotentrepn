import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWCoord

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Dual coordinates in the constructed basis. -/
theorem columnDot_repr {I : Type} [Fintype I] (u : I → I → ℂ) (d : Basis I ℂ (I → ℂ)) (h : ∀ i j, columnDot (u i) (d j) = if j = i then (1 : ℂ) else 0) (f : I → ℂ) (i : I) : d.repr f i = columnDot (u i) f := by
  have h' := columnDot_of_dual u (fun j => d j) h (fun j => d.repr f j) i
  simp only [d.sum_repr] at h'
  exact h'.symm

end BMSZ.Counting.Hecke
