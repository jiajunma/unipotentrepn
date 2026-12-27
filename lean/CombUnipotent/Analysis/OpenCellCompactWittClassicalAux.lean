import CombUnipotent.Analysis.OpenCellCompactWittClassicalMetric

/-! # The complex and conjugate-linear structures as real isometries -/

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

def generator (A : ClassicalGroup) : Bool → A.V →ₗ[ℝ] A.V
  | false => (Complex.I • (1 : Module.End ℂ A.V)).restrictScalars ℝ
  | true => {
    toFun := A.space.J
    map_add' := map_add _
    map_smul' := fun r x ↦ by
      change A.space.J (r • x) = r • A.space.J x
      rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul] }

def basic (i : Bool) : D →ₗ[ℝ] D :=
  C.e.toLinearMap.comp ((generator A i).comp C.e.symm.toLinearMap)

omit [FiniteDimensional ℝ D] in
theorem basic_apply (i x) : C.basic i (C.e x) = C.e (generator A i x) := by simp [basic]

omit [FiniteDimensional ℝ D] in
theorem basic_rotate (i x) : C.basic i (C.rotate x) = C.rotate (C.basic i x) := by
  obtain ⟨x,rfl⟩ := C.e.surjective x
  rw [C.rotate_apply,C.basic_apply,C.basic_apply,C.rotate_apply]
  cases i
  · exact congrArg C.e (map_smul A.space.L Complex.I x).symm
  · exact congrArg C.e (A.space.comm x)

include h in
omit [FiniteDimensional ℝ D] in
theorem basic_metric (i x y) : ⟪C.basic i x,C.basic i y⟫_ℝ = ⟪x,y⟫_ℝ := by
  obtain ⟨x,rfl⟩ := C.e.surjective x
  obtain ⟨y,rfl⟩ := C.e.surjective y
  rw [C.basic_apply,C.basic_apply,h,h]
  cases i
  · change (A.space.h (Complex.I • x) (Complex.I • y)).re = _
    rw [ClassicalSpace.h,ClassicalSpace.h,map_smul A.space.L,map_smulₛₗ A.space.J,map_smul,
      map_smul A.space.B,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
      Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  · change (A.space.h (A.space.J x) (A.space.J y)).re = _
    rw [ClassicalSpace.h,ClassicalSpace.h,← A.space.comm,A.space.B_J,Complex.conj_re]

def axis (h : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re) (i : Bool) : D ≃ₗᵢ[ℝ] D :=
  let v := (C.basic i).isometryOfInner (C.basic_metric h i)
  LinearIsometryEquiv.ofSurjective v (LinearMap.injective_iff_surjective.mp
    (show Function.Injective (C.basic i) from v.injective))

end MatrixCoordinates
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
