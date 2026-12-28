import CombUnipotent.Theory.GoodIntegralOscillatorTubeStabilizer

/-! # All finite compact sections lie in the Laurent algebra -/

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

include hc hψ in
theorem fixed_base (v : L.X) (y : R.native.K) (hy : e.distance u y = 0) (x : R.native.K) :
    B.compact v (y⁻¹*x) = B.compact v x := by
  let t : u.frame.native.large.comap R.native.K.subtype :=
    ⟨y⁻¹,u.frame.native.large.inv_mem ((e.distance_zero u y).mp hy)⟩
  have h := ((B.full (B.compact v)).mp (Set.mem_range_self v)).2 t x
  rw [SiegelFourier.inducing hc hψ,one_mul] at h
  exact h

theorem right_finite (v : L.X) (h : FiniteFunction (B.compact v)) :
    ⇑(B.compact v) ∈ e.regular B hc hψ := by
  have hz := e.in_regular B hc hψ
  let z : C(R.native.K,ℂ) := ⟨_,(e.regular_finite B hc hψ hz).cont⟩
  exact FiniteFunction.recover R.dk (e.regular B hc hψ)
    (fun _ hp ↦ e.regular_finite B hc hψ hp)
    (fun _ hp ↦ e.regular_translate B hc hψ hp) z hz (e.regular_star B hc hψ hz)
    (e.distance_one u) h (e.fixed_base B hc hψ v)

theorem exhaustive : e.Exhaustive B hc hψ :=
  e.of_regular B hc hψ (e.right_finite B hc hψ)

def compactTypes : (e.picture B hc hψ).Types :=
  e.types B hc hψ (e.exhaustive B hc hψ)

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
