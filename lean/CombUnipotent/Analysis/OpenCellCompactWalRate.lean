import CombUnipotent.Analysis.OpenCellCompactWalExponent

/-! # The deviation of the parabolic exponent from the restricted half-sum -/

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
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

def budget (o : Signature) (χ : ℝ) :=
  -o.kind.alpha * Cutoff.exponent o.kind o.dim χ

def degree (o : Signature) (χ : ℝ) := o.kind.mult * (power o + χ)

theorem positive_multiplicity (o : Signature) : 0 < o.kind.mult := by
  cases o.kind <;> norm_num [Kind.mult]

theorem rate_bound (o : Signature) (χ : ℝ) (i : Fin o.rank) :
    |degree o χ - ClassicalRoots.height o i| ≤ budget o χ := by
  have hm := positive_multiplicity o
  have he : 2 * o.kind.mult * ((i.val : ℝ) + 1) ≤ o.dim := by
    rw [← o.copies_eq]
    exact_mod_cast le_trans (Nat.mul_le_mul_left (2*o.copies) i.isLt) o.weight_bound
  have h₁ := mul_le_mul_of_nonneg_left he hm.le
  have h₂ : 0 ≤ o.kind.mult^2 * i.val := by positivity
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self χ) hm.le
  have h₄ := mul_le_mul_of_nonneg_left (neg_le_abs χ) hm.le
  unfold budget degree ClassicalRoots.height Cutoff.exponent Kind.beta Kind.alpha
  have h := exponent_nu o
  unfold Kind.alpha at h
  rw [show power o = _ from (sub_eq_iff_eq_add.mp h)]
  exact abs_le.mpr (by constructor <;> linarith)

theorem budget_positive (o : Signature) (χ : ℝ)
    (h : 2*o.copies*o.rank = o.dim) (hp : 0 < o.dim) : 0 ≤ budget o χ := by
  have hr : 0 < o.rank := Nat.pos_of_ne_zero (fun e ↦ by rw [e,mul_zero] at h; omega)
  exact (abs_nonneg _).trans (rate_bound o χ ⟨0,hr⟩)

theorem parabolic_upper (o : Signature) (χ : ℝ) (x : Coord o.rank) :
    degree o χ * (∑ i, x i) ≤ half o x + budget o χ * mass x := by
  rw [half_formula,mass,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right (rate_bound o χ i) (abs_nonneg (x i))
  rw [← abs_mul] at h
  have e := (le_abs_self _).trans h
  rw [sub_mul] at e
  unfold ClassicalRoots.height at e
  linarith

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
