import CombUnipotent.Theory.GoodIntegralOscillatorTubeAgreement

/-! # An explicit polynomial denominator with its relative weights -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)
open MvPolynomial
open Pf
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

open Motion
def power (u : F.Coordinates k) (d : ℕ) :=
  ((eval (e.point u false 1) (principalPfaffian n n))⁻¹ • principalPfaffian n n) ^ d

include B hc hψ in
theorem at_power (d : ℕ) (x : R.native.K) :
    eval (e.point u false x) (e.power u d) = Quat.det R x ^ d := by
  let c := eval (e.point u false 1) (principalPfaffian n n)
  have hn : c ≠ 0 := e.pfaffian_nonzero (B := B) hc hψ
  rw [power,map_pow,smul_eq_C_mul,map_mul,eval_C,e.full_pfaffian u false x,
    mul_comm _ (eval _ _),
    ← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  rfl

variable (u)

theorem off_power (d : ℕ) (i j : Point (Fin n)) (hij : i ≠ j) :
    field (Skew.row i j) (e.power u d) = 0 := by
  have h := (normalized (le_refl n)).fixed i j i.1.isLt j.1.isLt hij
  induction d with
  | zero => simp [power,field]
  | succ d ih =>
    unfold power at *
    rw [pow_succ,field_product,ih,field_scale,h,smul_zero,mul_zero,zero_mul,zero_add]

theorem weight_power (d : ℕ) (i : Point (Fin n)) :
    field (Skew.row i i) (e.power u d) = (d:ℂ) • e.power u d := by
  have h := (normalized (le_refl n)).determinant i i.1.isLt
  induction d with
  | zero => simp [power,field]
  | succ d ih =>
    unfold power at *
    rw [pow_succ,field_product,ih,field_scale,h,smul_mul_assoc,Nat.cast_succ,add_smul,one_smul]

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
