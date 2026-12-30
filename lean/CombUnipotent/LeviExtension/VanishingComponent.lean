import CombUnipotent.LeviExtension.AxisRetraction

/-! # Testing one component on the inducing axis -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.Columns
open MvPolynomial

/-- Zero evaluation at the unit point kills the restriction of that homogeneous component to the entire line. -/
theorem vanishing_component (a n : ℕ) (p : Plane) (h : eval ![1,0] (component a n p) = 0) :
  project Columns.t ![1,0] (component a n p) = 0 := by
  have hprod := project_component Columns.t ![1,0] a n p
  rw [h, map_zero, mul_zero] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero a inducing_coordinates.nonzero)

end BMSZ.Theory.LeviExtension.CompactLift
