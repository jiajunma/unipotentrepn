import CombUnipotent.Analysis.OpenCellCompactQuadraticDet

/-! # Any character trivial on the matrix kernel is trivial on all shears -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)

theorem coord_same {p q : P} (h : S.coord p = S.coord q)
    (hk : ∀ t, S.T t = 1 → ψ t = 1) : ψ p = ψ q := by
  have he : S.T p = S.T q := by rw [← S.decode_coord,h,S.decode_coord]
  have hz := hk (p*q⁻¹) (by rw [map_mul,he,← map_mul,mul_inv_cancel,map_one])
  calc
    ψ p = ψ (p*q⁻¹*q) := by rw [inv_mul_cancel_right]
    _ = ψ q := by rw [map_mul,hz,one_mul]

theorem dilate (x : D.rad) : (D.change ((2:ℝ) • D.eye)) x = (4:ℝ) • x := by
  apply Subtype.ext
  change ((2:ℝ) • (1:(U →L[ℝ] U))) * x.val * adjoint ((2:ℝ) • (1:(U →L[ℝ] U))) = (4:ℝ) • x.val
  rw [map_smul,adjoint_one,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,smul_smul]
  norm_num

theorem shear_trivial (hk : ∀ t, S.T t = 1 → ψ t = 1)
    (p : P) (h : S.A p = D.eye) : ψ p = 1 := by
  have hu : IsUnit ((2:ℝ) • D.eye).val := by
    have he := (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map
      (algebraMap ℝ (U →L[ℝ] U))
    rw [Algebra.algebraMap_eq_smul_one] at he
    exact he
  obtain ⟨s,hs⟩ := S.A_onto _ hu
  have ht : (D.eye,(1/3:ℝ) • S.Y p) ∈ Set.range S.coord := by
    rw [S.range_coord]
    exact isUnit_one
  obtain ⟨t,ht⟩ := ht
  obtain ⟨htA,htY⟩ := Prod.mk.inj ht
  have idchange (x : D.rad) : D.change D.eye x = x := by
    apply Subtype.ext
    change (1:(U →L[ℝ] U))*x.val*adjoint (1:(U →L[ℝ] U)) = x.val
    rw [adjoint_one,one_mul,mul_one]
  have he : S.coord (s*t) = S.coord (p*(t*s)) := by
    apply Prod.ext
    · change S.A (s*t) = S.A (p*(t*s))
      rw [S.A_mul,S.A_mul,S.A_mul,h,htA,D.eye_left,D.eye_left,D.left_eye]
    · change S.Y (s*t) = S.Y (p*(t*s))
      rw [S.shear_mul,S.shear_mul,S.shear_mul,h,htA,hs,idchange,idchange,
        dilate,htY]
      module
  have hx := S.coord_same ψ he hk
  rw [map_mul,map_mul,map_mul,mul_comm (ψ t),← map_mul ψ s] at hx
  have hi : IsUnit (ψ (s*t)) := (Group.isUnit (s*t)).map ψ
  exact hi.mul_right_cancel (by rw [one_mul]; exact hx.symm)
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
