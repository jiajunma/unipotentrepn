import CombUnipotent.Theory.GoodIntegralOscillatorTubeRecover

/-! # A compact Laurent polynomial vanishing precisely at the base plane -/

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

variable (u)
def discrepancy (x : R.native.K) (j : Slot (Fin n)) :=
  e.Z u x j.1 j.2 - e.Z u 1 j.1 j.2

def distance (x : R.native.K) :=
  ∑ j, e.discrepancy u x j * conj (e.discrepancy u x j)

theorem distance_one : e.distance u 1 = 0 := by
  simp [distance,discrepancy]

theorem base_of_zero {x : R.native.K} (hx : e.distance u x = 0) :
    e.Z u x = e.Z u 1 := by
  have ht := congrArg Complex.re hx
  simp only [distance,Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.zero_re] at ht
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ Complex.normSq_nonneg (e.discrepancy u x j))).mp ht
  exact Matrix.ext fun i j ↦ sub_eq_zero.mp
    (Complex.normSq_eq_zero.mp (h (i,j) (Finset.mem_univ _)))

variable {u}
theorem in_regular : e.distance u ∈ e.regular B hc hψ := by
  have hd (j : Slot (Fin n)) : (fun x ↦ e.discrepancy u x j) ∈ e.regular B hc hψ :=
    e.polynomial_regular B hc hψ ((e.algebra u).sub_mem
      (e.entries_polynomial u j.1 j.2) (e.constant u _))
  have ht (j : Slot (Fin n)) :
      (fun x ↦ e.discrepancy u x j * conj (e.discrepancy u x j)) ∈ e.regular B hc hψ :=
    (e.regular B hc hψ).mul_mem (hd j) (e.regular_star B hc hψ (hd j))
  unfold distance
  simpa only [Finset.sum_fn] using
    (e.regular B hc hψ).sum_mem (t := Finset.univ) (fun j _ ↦ ht j)

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
