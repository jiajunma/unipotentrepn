import CombUnipotent.Theory.GoodIntegralOscillatorTubeLaurent
import CombUnipotent.Theory.GoodIntegralOscillatorTubeAdjugate

/-! # One polynomial orientation suffices for both sets of compact sections -/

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

def regular : Subalgebra ℂ (R.native.K → ℂ) :=
  Laurent.algebra (e.algebra u) (e.det_polynomial (B := B) hc hψ)

theorem polynomial_regular : e.algebra u ≤ e.regular B hc hψ :=
  Laurent.base _ _

theorem entry_regular (b : Bool) (i j : Point (Fin n)) :
    (fun x ↦ star b (e.Z u x i j)) ∈ e.regular B hc hψ := by
  cases b
  · exact e.polynomial_regular B hc hψ (e.entries_polynomial u i j)
  exact ⟨2,e.conjugate_entries u i j⟩

theorem point_regular (b : Bool) (j : Slot (Fin n)) :
    (fun x ↦ e.point u b x j) ∈ e.regular B hc hψ := by
  simp only [point,div_eq_mul_inv]
  exact (e.regular B hc hψ).mul_mem (e.entry_regular B hc hψ b j.1 j.2)
    ((e.regular B hc hψ).algebraMap_mem _)

theorem power_regular (b : Bool) (d : ℤ) :
    (fun x ↦ star b (Quat.det R x) ^ d) ∈ e.regular B hc hψ := by
  have he (m : ℤ) : (fun x ↦ Quat.det R x ^ m) ∈ e.regular B hc hψ :=
    Laurent.powers _ _ (fun x ↦ norm_ne_zero_iff.mp ((Quat.unitary x).trans_ne one_ne_zero)) m
  cases b
  · exact he d
  simpa only [star,ite_true,zpow_neg,← inv_zpow,Complex.inv_eq_conj (Quat.unitary _)]
    using he (-d)

theorem value_regular (b : Bool) (a : ℤ) (p : Polynomials n) :
    e.value u b a p ∈ e.regular B hc hψ :=
  (e.regular B hc hψ).mul_mem (e.power_regular B hc hψ b _)
    (Laurent.substitute _ (e.point_regular B hc hψ b) p)

theorem regular_section {f : R.native.K → ℂ} (hf : f ∈ e.regular B hc hψ) :
    ∃ a p, Alternating p ∧ e.value u false a p = f := by
  obtain ⟨d,p,hp,h⟩ := hf
  refine ⟨(d:ℤ) - n,p,hp,?_⟩
  funext x
  have hn : Quat.det R x ≠ 0 := norm_ne_zero_iff.mp ((Quat.unitary x).trans_ne one_ne_zero)
  specialize h x
  change eval (e.point u false x) p = Quat.det R x ^ d * f x at h
  change Quat.det R x ^ (-((d:ℤ)-n) - n) * eval (e.point u false x) p = f x
  rw [h,show -((d:ℤ)-n)-n = -(d:ℤ) by omega,zpow_neg,zpow_natCast,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul]

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
