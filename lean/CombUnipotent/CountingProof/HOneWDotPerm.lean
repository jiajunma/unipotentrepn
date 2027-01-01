import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Invariance under a simultaneous change of indices. -/
theorem regular_sum_subst [Fintype W] (p : W × W) (F : W → ℂ) :
    (∑ x : W, F (p.1⁻¹ * x * p.2)) = ∑ x : W, F x := by
  exact Equiv.sum_comp ((Equiv.mulLeft p.1⁻¹).trans (Equiv.mulRight p.2)) F

end BMSZ.Counting.Hecke
