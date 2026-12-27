import CombUnipotent.Analysis.OpenCellCompactWalTwoTraces

/-! # Commutation of the averaging operators on endomorphisms -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace Matrix

namespace Compact.Siegel
namespace Radical
open ContinuousLinearMap
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
local notation "Mat" => (D →L[ℝ] D)

theorem twist_one : twist (1 : Mat) = 1 := by
  apply LinearMap.ext
  intro X
  change 1*X*adjoint 1 = X
  rw [one_mul,adjoint_one,mul_one]

theorem twist_mul (A B : Mat) : twist A * twist B = twist (A*B) := by
  apply LinearMap.ext
  intro X
  change A*(B*X*adjoint B)*adjoint A = A*B*X*adjoint (A*B)
  simp only [adj_mul,mul_assoc]

theorem twist_neg (A : Mat) : twist (-A) = twist A := by
  apply LinearMap.ext
  intro X
  change (-A)*X*adjoint (-A) = A*X*adjoint A
  rw [map_neg,neg_mul,neg_mul,mul_neg,neg_neg]

theorem twist_flip (A : Mat) : flip D * twist A = twist A * flip D := by
  apply LinearMap.ext
  intro X
  change adjoint (A*X*adjoint A) = A*adjoint X*adjoint A
  rw [adj_mul,adj_mul,adjoint_adjoint,mul_assoc]

theorem flip_squared : flip D * flip D = 1 := by
  apply LinearMap.ext
  intro X
  exact adjoint_adjoint X

theorem twist_fixed (A : Mat) (hh : A*adjoint A = 1) (hh' : adjoint A*A = 1)
    (X : Mat) : twist A X = X ↔ X*A = A*X := by
  change A*X*adjoint A = X ↔ _
  constructor
  · intro h
    nth_rw 1 [← h]
    rw [mul_assoc,hh',mul_one]
  · intro h
    rw [← h,mul_assoc,hh,mul_one]

theorem flip_fixed {d : ℝ} (X : Mat) :
    flip D X = (-d) • X ↔ ∀ x y, ⟪X y,x⟫_ℝ + d * ⟪y,X x⟫_ℝ = 0 := by
  change adjoint X = (-d) • X ↔ _
  constructor
  · intro h x y
    rw [← adjoint_inner_right,h]
    change ⟪y,(-d) • X x⟫_ℝ + _ = _
    rw [real_inner_smul_right,neg_mul,neg_add_cancel]
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    change ⟪y,adjoint X x⟫_ℝ = ⟪y,(-d) • X x⟫_ℝ
    rw [adjoint_inner_right,real_inner_smul_right,neg_mul]
    exact eq_neg_of_add_eq_zero_left (h x y)

end Radical
end Compact.Siegel
end BMSZ.Analysis.OpenCell
