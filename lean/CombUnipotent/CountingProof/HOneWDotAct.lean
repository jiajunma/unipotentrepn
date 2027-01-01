import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWDotPerm
import CombUnipotent.CountingProof.HOneWAct

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Adjoint of a regular operator. -/
theorem regular_dot_adjoint [Fintype W] (p : W × W) (f g : W → ℂ) :
    columnDot f (regularOperator p g) = columnDot (regularOperator p⁻¹ f) g := by
  classical
  unfold columnDot
  rw [← regular_sum_subst p (fun x => regularOperator p⁻¹ f x * g x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [regularOperator_apply]
  have hx : (p⁻¹).1⁻¹ * (p.1⁻¹ * x * p.2) * (p⁻¹).2 = x := by
    change (p.1⁻¹)⁻¹ * (p.1⁻¹ * x * p.2) * p.2⁻¹ = x
    simp [mul_assoc]
  rw [hx]

end BMSZ.Counting.Hecke
