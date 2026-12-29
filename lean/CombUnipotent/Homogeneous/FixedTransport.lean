import CombUnipotent.Homogeneous.PaintRecursion
import CombUnipotent.Homogeneous.InitialClass

/-! # Transport of orbit data across equal shapes and equal types -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

def moveFixed (C : ClassicalSpace V) (hk : b = k) (hs : xs = ys) :
    FixedData C b xs →ₗ[ℤ] FixedData C k ys := by
  subst k ys
  exact LinearMap.id

theorem moveFixed_marks (hb : Realizes C b) (ha : Realizes C k) (hk : b = k) (hs : xs = ys)
    (u : FixedData C b xs) :
    fixedMarks ha ys (moveFixed C hk hs u) = fixedMarks hb xs u := by
  subst k ys
  rfl

theorem moveFixed_nonneg (hk : b = k) (hs : xs = ys)
    {u : FixedData C b xs} (hu : ∀ z, 0 ≤ u z) (z : fixedPoints C k ys) :
    0 ≤ moveFixed C hk hs u z := by
  subst k ys
  exact hu z

/-- The group containing the geometric expansion at an actual extended painting. -/
abbrev Expansion (C : ClassicalSpace V) (p : Paint xs) :=
  FixedData C p.kind (paintShape p)

abbrev Factors (C : ClassicalSpace V) (p : Paint xs) :=
  fixedPoints C p.kind (paintShape p)

omit [FiniteDimensional ℂ V] in
theorem painting_valid {p : Paint xs} (hs : C.gradingSignature = p.sign) :
    Analysis.RootDensity.Valid p.kind C.gradingSignature.1 C.gradingSignature.2 := by
  rw [hs]
  exact paint_valid p

theorem painting_size {p : Paint xs} (hs : C.gradingSignature = p.sign) :
    (paintShape p).sum = finrank ℂ V := by
  rw [← paint_dimension,← hs,C.gradingSignature_sum]

end BMSZ.Homogeneous
