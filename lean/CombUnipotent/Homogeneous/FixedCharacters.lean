import CombUnipotent.Homogeneous.FixedTransport

/-! # The two optional determinant twists on the fixed groups -/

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

variable (hb : Realizes C b) (a : Bool) (p : ℕ)
  (ha : a = true → b = .B ∨ b = .D)

omit [FiniteDimensional ℂ V] in
theorem orthogonal_flags (hb : Realizes C b) (ho : b = .B ∨ b = .D) :
    C.d = 1 ∧ C.ε = 1 := by
  rcases ho with rfl|rfl <;> exact hb

/-- Use p = 1 on the source, p = 0 on the target. -/
def optionalDet : FixedData C b xs →ₗ[ℤ] FixedData C b xs :=
  if he : a = true then
    twistData (dataCover_classical C b) hb (orthogonal_flags hb (ha he)).1 p 1
  else LinearMap.id

theorem optionalDet_nonneg {u : FixedData C b xs} (hu : ∀ z, 0 ≤ u z) (z : fixedPoints C b xs) :
    0 ≤ optionalDet hb a p ha u z := by
  rw [optionalDet]
  split
  · exact twistData_nonneg _ _ _ _ _ hu _
  exact hu z

theorem optionalDet_marks (u : FixedData C b xs) :
    fixedMarks hb xs (optionalDet hb a p ha u) =
      if a then linearTwist ((-1)^p) (-1) (fixedMarks hb xs u) else fixedMarks hb xs u := by
  rw [optionalDet]
  split
  next he =>
    have ho := orthogonal_flags hb (ha he)
    simpa only [pow_one,fixedMarks] using
      twistData_marks (dataCover_classical C b) hb ho.1 ho.2 p 1 (dataCover_correction C b) u
  rfl

theorem optionalDet_input (u : FixedData C b xs) :
    fixedMarks hb xs (optionalDet hb a 1 ha u) = inputMap a (fixedMarks hb xs u) := by
  rw [optionalDet_marks,pow_one,inputMap]
  split <;> rfl

theorem optionalDet_output (u : FixedData C b xs) :
    fixedMarks hb xs (optionalDet hb a 0 ha u) = outputMap a (fixedMarks hb xs u) := by
  rw [optionalDet_marks,pow_zero,outputMap]
  split <;> rfl

end BMSZ.Homogeneous
