import CombUnipotent.Analysis.OpenCellCompactWittGroupClosed

/-! # The metric and the real form on the defining complex module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}

open scoped InnerProductSpace
namespace MatrixCoordinates
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {A₀ : A.G →* (D →L[ℝ] D)} (C : MatrixCoordinates A A₀)
  (h : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re)

def rotate : D →ₗ[ℝ] D :=
  C.e.toLinearMap.comp ((A.space.L.restrictScalars ℝ).comp C.e.symm.toLinearMap)

omit [FiniteDimensional ℝ D] in
theorem rotate_apply (x) : C.rotate (C.e x) = C.e (A.space.L x) := by
  simp [rotate]

include h in
omit [FiniteDimensional ℝ D] in
theorem rotate_metric (x y) : ⟪C.rotate x,C.rotate y⟫_ℝ = ⟪x,y⟫_ℝ := by
  obtain ⟨x,rfl⟩ := C.e.surjective x
  obtain ⟨y,rfl⟩ := C.e.surjective y
  rw [C.rotate_apply,C.rotate_apply,h,h,ClassicalSpace.h,ClassicalSpace.h,A.space.comm,A.space.B_L]

def realForm (x y) := ⟪C.rotate y,x⟫_ℝ

include h in
omit [FiniteDimensional ℝ D] in
theorem realForm_apply (x y) : C.realForm (C.e x) (C.e y) =
    (A.space.B x (A.space.J y)).re := by
  rw [realForm,real_inner_comm,C.rotate_apply,h,ClassicalSpace.h,A.space.comm,A.space.B_L]

omit [FiniteDimensional ℝ D] in
theorem square (x) : C.rotate (C.rotate x) = A.space.d.re • x := by
  obtain ⟨x,rfl⟩ := C.e.surjective x
  rw [C.rotate_apply,C.rotate_apply,A.space.L_sq,← map_smul]
  rcases sq_eq_one_iff.mp (show A.space.d^2 = 1 from (pow_two _).trans A.space.d_sq) with hd|hd
  · simp [hd]
  · simp [hd]

include h in
omit [FiniteDimensional ℝ D] in
theorem flip (x y) : ⟪C.rotate x,y⟫_ℝ = A.space.d.re * ⟪C.rotate y,x⟫_ℝ := by
  rw [← C.rotate_metric h (C.rotate x) y,C.square,real_inner_smul_left,real_inner_comm]

def operator (h : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re) : D ≃ₗ[ℝ] D :=
  let f := C.rotate
  have hi : Function.Injective f := by
    intro x y he
    apply sub_eq_zero.mp
    rw [← norm_eq_zero,← sq_eq_zero_iff,← real_inner_self_eq_norm_sq,
      ← C.rotate_metric h,map_sub,he,sub_self,inner_zero_left]
  LinearEquiv.ofBijective f ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

end MatrixCoordinates
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
