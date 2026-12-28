import CombUnipotent.Theory.GoodIntegralOscillatorTubeContrary
import CombUnipotent.Theory.GoodIntegralOscillatorMotionPermutation

/-! # Reversing the pair order in a shifted dual highest vector -/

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
def reversePairs (n : ℕ) : Equiv.Perm (Point (Fin n)) where
  toFun j := (j.1.rev,j.2)
  invFun j := (j.1.rev,j.2)
  left_inv j := by simp
  right_inv j := by simp

theorem twice_reverse (j : Point (Fin n)) : reversePairs n (reversePairs n j) = j :=
  (reversePairs n).left_inv j

def reversed (f : Polynomials n) := transport (reversePairs n) f

theorem reversed_row (i j : Point (Fin n)) (f : Polynomials n) :
    field (Skew.row i j) (reversed f) =
      reversed (field (Skew.row (reversePairs n i) (reversePairs n j)) f) := by
  simpa only [twice_reverse,reversed] using
    transport_field (reversePairs n) (reversePairs n i) (reversePairs n j) f

variable {d : ℕ} {f p : Polynomials n} {x : Fin n → ℤ} {a : ℤ}
  (hf : Alternating f) (hp : Model p (liftWeight x a))
  (he : ∀ y, eval (e.point u false y) f = Quat.det R y ^ d * eval (e.point u true y) p)

include B hc hψ hf hp he in
theorem reverse_highest :
    Highest (reversed f)
      (fun r ↦ (liftWeight (mirror x) ((d:ℤ)-a-2*n) r.1 : ℂ)) := by
  refine ⟨Motion.skew _ hf,?_,?_⟩
  · intro i j hij
    have hr : (reversePairs n j).1 < (reversePairs n i).1 := Fin.rev_lt_rev.mpr hij
    rw [reversed_row,e.opposite_raise (B := B) hc hψ hf hp he _ _ hr,reversed,map_zero]
  intro i
  rw [reversed_row,e.opposite_weight (B := B) hc hψ hf hp he]
  have hw : (d:ℂ) - (liftWeight x a (reversePairs n i).1 : ℂ) =
      (liftWeight (mirror x) ((d:ℤ)-a-2*n) i.1 : ℂ) := by
    change (d:ℂ) - (liftWeight x a i.1.rev : ℂ) = _
    simp only [liftWeight,mirror,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      Int.cast_ofNat]
    ring
  rw [hw,reversed,map_smul]
  rfl

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
