import CombUnipotent.Analysis.OpenCellCompactWalAxes

/-! # A rank formula independent of a choice of real or quaternionic basis -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace Matrix

namespace Compact.Siegel
namespace Radical
open ContinuousLinearMap
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
local notation "Mat" => (D →L[ℝ] D)

theorem tr_flip : LinearMap.trace ℝ _ (flip D) = Module.finrank ℝ D := by
  simpa only [twist_one,one_mul,tr_one] using trace_twist_flip (1 : Mat)

theorem tr_identity : LinearMap.trace ℝ _ (1 : Module.End ℝ Mat) =
    (Module.finrank ℝ D : ℝ) ^ 2 := by
  simpa only [twist_one,tr_one] using trace_twist (1 : Mat)

variable {A B : D →L[ℝ] D} {s d : ℝ}
theorem Axes.rank (p : Axes A B s d) (S : Submodule ℝ Mat)
    (hS : ∀ X, X ∈ S ↔ X*A=A*X ∧ X*B=B*X ∧
      ∀ x y, ⟪X y,x⟫_ℝ + d * ⟪y,X x⟫_ℝ = 0) :
    (Module.finrank ℝ S : ℝ) =
      (Module.finrank ℝ D : ℝ) * (Module.finrank ℝ D - 2*d*s) / 8 := by
  rw [← (p.project S hS).trace,average]
  simp only [mul_add,add_mul,mul_one,one_mul,twist_mul,mul_smul_comm,
    map_smul,map_add,smul_eq_mul,tr_flip,tr_identity,trace_twist_flip,trace_twist,
    p.i,p.j,p.ij,tr_one,p.tr_i,p.tr_j,p.tr_ij,tr_smul,tr_neg]
  ring

end Radical
end Compact.Siegel
end BMSZ.Analysis.OpenCell
