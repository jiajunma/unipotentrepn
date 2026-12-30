import CombUnipotent.LeviExtension.AxisRetraction

/-! # Distinct total degrees in one row -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.Columns
open MvPolynomial

/-- The projections for distinct total degrees have zero composite. -/
theorem component_orthogonal (a m n : ℕ) (p : Plane) (h : m ≠ n) :
  component a m (component a n p) = 0 := by
  by_cases hm : a ≤ m
  · by_cases hn : a ≤ n
    · simp only [component, ite_eq_left hm, ite_eq_left hn]
      apply MvPolynomial.ext
      intro d
      simp only [coeff_homogeneousComponent, map_zero]
      have hmn : m - a ≠ n - a := by omega
      by_cases hd : d.degree = m - a
      · simp [hd, hmn]
      · simp [hd]
    · simp [component, hm, hn, map_zero]
  · simp [component, hm]

end BMSZ.Theory.LeviExtension.CompactLift
