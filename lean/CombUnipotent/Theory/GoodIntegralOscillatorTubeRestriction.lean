import CombUnipotent.Theory.GoodIntegralOscillatorTubeFiniteBlock

/-! # Invariant polynomial functions on the compact quotient -/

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
variable (u : F.Coordinates k)

open MvPolynomial
variable (b : Bool) (a : ℤ) (p : Polynomials n)

def point (x : R.native.K) (j : Slot (Fin n)) := star b (e.Z u x j.1 j.2) / 2

def value (x : R.native.K) := star b (Quat.det R x) ^ (-a - (n:ℤ)) * eval (e.point u b x) p

theorem point_finite (j : Slot (Fin n)) : FiniteFunction (fun x ↦ e.point u b x j) := by
  have h := e.graph_finite u j.1 j.2
  simp only [point,div_eq_mul_inv]
  cases b
  · exact h.mul (FiniteFunction.constant _)
  exact h.conjugate.mul (FiniteFunction.constant _)

theorem finite : FiniteFunction (e.value u b a p) := by
  have he : FiniteFunction (fun x ↦ star b (Quat.det R x) ^ (-a - (n:ℤ))) := by
    have h := FiniteFunction.character _
      (SiegelFourier.cont (Quat.det R) (Quat.continuous R) (-a - (n:ℤ)))
    cases b
    · exact h
    simpa only [star,ite_true,SiegelFourier.power,MonoidHom.coe_mk,OneHom.coe_mk,
      map_zpow₀] using h.conjugate
  exact he.mul (FiniteFunction.polynomial (e.point_finite u b) p)

theorem invariant {y : R.native.K} (hy : y.val ∈ u.frame.native.large) (x : R.native.K) :
    e.Z u (y*x) = e.Z u x := by
  let d : u.frame.native.large := ⟨y.val,hy⟩
  have he (T : R.V →ₗ[ℂ] Vec n) :
      (e.frame u).block T (y*x).val = (e.frame u).block T x.val * (e.frame u).action d⁻¹ :=
    (e.frame u).product T d x.val
  have ht : e.top u (y*x) = e.Z u x * e.bottom u (y*x) := by
    rw [top,bottom,he,he,← mul_assoc]
    exact congrArg (· * _) (e.quotient u x)
  rw [Z,ht,mul_assoc,Matrix.mul_nonsing_inv _ (e.lower_unit u (y*x)),mul_one]

theorem covariant (hc : s = .Cstar) {y : R.native.K} (hy : y.val ∈ u.frame.native.large)
    (x : R.native.K) : e.value u b a p (y*x) = e.value u b a p x := by
  unfold value point
  rw [e.invariant u hy,map_mul,Quat.trivial hc hy,one_mul]

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
