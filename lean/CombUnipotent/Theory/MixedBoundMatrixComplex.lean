import CombUnipotent.Theory.MixedBoundMatrixNatural

/-! # Real and imaginary parts in the first filtered piece -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} (v : Realization S D)
attribute [local instance 2000] LieRing.ofAssociativeRing


theorem lift_zero : liftReal v 0 = 0 := by
  have h : tangentMatrix v.cover 0 = 0 :=
    Subtype.ext (map_zero (matrices S.space))
  rw [liftReal,Realization.element,h,map_zero,map_zero]

theorem lift_add (X Y : real S.space) :
    liftReal v (X+Y) = liftReal v X + liftReal v Y := by
  have h : tangentMatrix v.cover (X+Y) = tangentMatrix v.cover X + tangentMatrix v.cover Y :=
    Subtype.ext (map_add (matrices S.space) X.val Y.val)
  simp only [liftReal,Realization.element,h,map_add]

theorem lift_smul (r : ℝ) (X : real S.space) :
    liftReal v (r • X) = (r:ℂ) • liftReal v X := by
  have h : tangentMatrix v.cover (r • X) = r • tangentMatrix v.cover X :=
    Subtype.ext (map_smul (matrices S.space) r X.val)
  rw [liftReal,liftReal,Realization.element,Realization.element,h,map_smul,
    ← map_smul v.iso.symm (r:ℂ),Complex.coe_smul]
  rfl

theorem complex_lift (z : ℂ) (X Y : real S.space) :
    z • (liftReal v X + Complex.I • liftReal v Y) =
      liftReal v (z.re • X + (-z.im) • Y) +
      Complex.I • liftReal v (z.im • X + z.re • Y) := by
  simp only [lift_add,lift_smul,Complex.ofReal_neg,smul_add,smul_smul]
  rw [show z*Complex.I = -((z.im):ℂ) + Complex.I*z.re by apply Complex.ext <;> simp]
  conv_lhs => lhs; rw [← Complex.re_add_im z]
  rw [add_smul,add_smul,mul_comm _ Complex.I,add_add_add_comm]

end BMSZ.Theory.MixedBound
