import CombUnipotent.Theory.GoodIntegralOscillatorTubeReverse
import CombUnipotent.Theory.GoodIntegralOscillatorCompactHighest

/-! # The reversed highest vector belongs to both compact spans -/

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
variable {f p : Polynomials n} {d : ℕ} {x : Fin n → ℤ} {a : ℤ}

theorem opposite_section
    (he : ∀ y, eval (e.point u false y) f = Quat.det R y ^ d * eval (e.point u true y) p)
    (a : ℤ) : (e.picture B hc hψ).embed false ((d:ℤ)-a-2*n) f =
      (e.picture B hc hψ).embed true a p := by
  let D := e.picture B hc hψ
  apply B.inj
  apply ContinuousMap.ext
  intro y
  rw [D.evaluate,D.evaluate]
  change Quat.det R y ^ (-((d:ℤ)-a-2*n)-n) * eval (e.point u false y) f =
    conj (Quat.det R y) ^ (-a-(n:ℤ)) * eval (e.point u true y) p
  have hn : Quat.det R y ≠ 0 := norm_ne_zero_iff.mp ((Quat.unitary y).trans_ne one_ne_zero)
  rw [he,← zpow_natCast,← mul_assoc,← zpow_add₀ hn,
    show -((d:ℤ)-a-2*n)-n+d = -(-a-n) by omega,zpow_neg,
    ← inv_zpow,Complex.inv_eq_conj (Quat.unitary y)]

theorem highest_member (hx : Antitone x)
    (h : Highest f (fun r ↦ (liftWeight x a r.1 : ℂ))) :
    (e.picture B hc hψ).embed false a f ∈ e.label B hc hψ false x := by
  by_cases hn : f = 0
  · rw [hn,map_zero]
    exact Submodule.zero_mem _
  have ha : Antitone (liftWeight x a) := fun _ _ he ↦ add_le_add_left (hx he) _
  obtain ⟨p,hp,c,rfl⟩ := Fischer.Skew.Compact.canonical h hn ha
  rw [e.label_eq B hc hψ false hx hp,map_smul]
  exact Submodule.smul_mem _ _ (contains _)

theorem stable_reverse {V : Submodule ℂ L.X} (hV : Stable L V)
    (h : (e.picture B hc hψ).embed false a f ∈ V) :
    (e.picture B hc hψ).embed false a (reversed f) ∈ V := by
  let D := e.picture B hc hψ
  have hc' := (e.adapted D (e.polynomial_coordinates B hc hψ)).congruences (e.standard u)
  exact D.stable_matrix hc' false a _ (perm_unitary (reversePairs n)) hV h

theorem unreversed (f : Polynomials n) : reversed (reversed f) = f :=
  backwards (reversePairs n) f

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
