import CombUnipotent.LeviExtension.AxisRetraction

/-! # The shifted homogeneous projection -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.Columns
open MvPolynomial

/-- Projection to the same total degree acts as the identity on an individual component. -/
theorem component_idem (a n : ℕ) (p : Plane) :
  component a n (component a n p) = component a n p := by
  by_cases h : a ≤ n
  · simp only [component, if_pos h]
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs <;> rfl
  · simp only [component, if_neg h]

end BMSZ.Theory.LeviExtension.CompactLift
