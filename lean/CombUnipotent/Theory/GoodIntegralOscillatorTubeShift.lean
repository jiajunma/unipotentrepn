import CombUnipotent.Theory.GoodIntegralOscillatorTubeDeterminant
import CombUnipotent.Theory.GoodIntegralOscillatorCompactLift

/-! # One shift of a compact highest section -/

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
open Analysis.OpenCell.Compact
open MvPolynomial
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

open Pf
variable (b : Bool) (a : ℤ)

theorem shift (p : Polynomials n) :
    (e.picture B hc hψ).embed b (a+1) (principalPfaffian n n * p) =
      eval (e.point u b 1) (principalPfaffian n n) • (e.picture B hc hψ).embed b a p := by
  let D := e.picture B hc hψ
  apply B.inj
  apply ContinuousMap.ext
  intro x
  rw [map_smul,smul_apply,D.evaluate,D.evaluate]
  change star b (Quat.det R x) ^ (-(a+1) - (n:ℤ)) *
    eval (e.point u b x) (principalPfaffian n n * p) = _
  rw [map_mul,e.full_pfaffian]
  have hn : Quat.det R x ≠ 0 := norm_ne_zero_iff.mp ((Quat.unitary x).trans_ne one_ne_zero)
  have hb : star b (Quat.det R x) ≠ 0 := by cases b <;> simp [star,hn]
  rw [← mul_assoc,← mul_assoc,← zpow_add_one₀ hb,
    show -(a+1) - (n:ℤ) + 1 = -a-n by omega,smul_eq_mul,mul_assoc,mul_left_comm]
  rfl

theorem shift_space {p : Polynomials n} {x : Fin n → ℤ}
    (hp : Model p (liftWeight x a)) :
    generated L ((e.picture B hc hψ).embed b (a+1) (principalPfaffian n n * p)) =
      generated L ((e.picture B hc hψ).embed b a p) := by
  have hl : generated L ((e.picture B hc hψ).embed b (a+1) (principalPfaffian n n * p)) ≤
      generated L ((e.picture B hc hψ).embed b a p) := by
    apply generated_le (stable_generated _)
    rw [e.shift]
    exact Submodule.smul_mem _ _ (contains _)
  exact le_antisymm hl ((e.simple B hc hψ b a hp).simple _ hl (stable_generated _)
    (e.simple B hc hψ b _ (shifted hp)).nonzero)

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
