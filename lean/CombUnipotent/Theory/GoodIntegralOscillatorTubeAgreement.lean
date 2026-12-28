import CombUnipotent.Theory.GoodIntegralOscillatorTubeConjugate
import CombUnipotent.Theory.GoodIntegralOscillatorMotionCompare

/-! # Compact equality can be differentiated in both orientations -/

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
include B hc hψ

theorem matching {f t p : Polynomials n}
    (hf : ∀ x, eval (e.point u false x) f =
      eval (e.point u false x) t * eval (e.point u true x) p) (x : R.native.K) :
    Agreement (e.point u false x) (e.point u true x) f t p := by
  let D := e.picture B hc hψ
  have h := (e.adapted D (e.polynomial_coordinates B hc hψ)).congruences (e.standard u)
  intro M hu
  obtain ⟨k,hk⟩ := h _ hu
  have he (j) : D.Z (x*k) j = Motion.substitute (tensor M) (D.Z x) j := by
    rcases j with ⟨i,j⟩
    exact (congrArg (fun T ↦ T i j) (hk x)).trans (D.coordinates x _ i j).symm
  have hl : Motion.substitute (tensor M) (e.point u false x) = e.point u false (x*k) := by
    funext j
    exact (halves _ (D.Z x) j).trans (congrArg (· / 2) (he j).symm)
  have hr : Motion.substitute (tensor (bar M)) (e.point u true x) = e.point u true (x*k) := by
    funext j
    refine (halves _ (fun i ↦ conj (D.Z x i)) j).trans ?_
    exact congrArg (· / 2) ((substitute_bar M (D.Z x) j).symm.trans (congrArg conj (he j).symm))
  rw [evaluation,evaluation,evaluation,hl,hr,hf]

theorem denominator {p : Polynomials n} :
    ∃ (d : ℕ) (f : Polynomials n), Alternating f ∧ ∀ x,
      eval (e.point u false x) f = Quat.det R x ^ d * eval (e.point u true x) p := by
  have h : (fun x ↦ eval (e.point u true x) p) ∈ e.regular B hc hψ :=
    Laurent.substitute _ (e.point_regular B hc hψ true) p
  obtain ⟨d,f,hf,he⟩ := h
  exact ⟨d,f,hf,he⟩

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
