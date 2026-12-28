import CombUnipotent.Theory.GoodIntegralOscillatorTubeRegular

/-! # A common polynomial realization and compact conjugation -/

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

theorem realize_regular {v : L.X} (hv : ⇑(B.compact v) ∈ e.regular B hc hψ) :
    ∃ a p, Alternating p ∧ (e.picture B hc hψ).embed false a p = v := by
  obtain ⟨a,p,hp,he⟩ := e.regular_section B hc hψ hv
  refine ⟨a,p,hp,B.inj (ContinuousMap.ext fun x ↦ ?_)⟩
  rw [(e.picture B hc hψ).evaluate]
  exact congrFun he x

theorem one_orientation (b : Bool) (a : ℤ) (p : Polynomials n) :
    ∃ d q, Alternating q ∧ (e.picture B hc hψ).embed false d q =
      (e.picture B hc hψ).embed b a p := by
  apply e.realize_regular
  have he : ⇑(B.compact ((e.picture B hc hψ).embed b a p)) = e.value u b a p :=
    funext ((e.picture B hc hψ).evaluate b a p)
  rw [he]
  exact e.value_regular B hc hψ b a p

theorem regular_finite {f : R.native.K → ℂ} (hf : f ∈ e.regular B hc hψ) :
    FiniteFunction f := by
  obtain ⟨a,p,_,rfl⟩ := e.regular_section B hc hψ hf
  exact e.finite u false a p

theorem regular_translate {f : R.native.K → ℂ} (hf : f ∈ e.regular B hc hψ)
    (k : R.native.K) : (fun x ↦ f (x*k)) ∈ e.regular B hc hψ := by
  obtain ⟨a,p,_,rfl⟩ := e.regular_section B hc hψ hf
  let D := e.picture B hc hψ
  let q := Picture.transform false (e.rotation u k) p
  let c := Quat.det R k ^ (-a - (n:ℤ))
  have he : (fun x ↦ e.value u false a p (x*k)) =
      (fun _ ↦ c) * e.value u false a q := by
    funext x
    change star false (Quat.det R (x*k)) ^ (-a - (n:ℤ)) *
      eval (fun j ↦ star false (D.Z (x*k) j) / 2) p = _
    rw [← D.evaluate]
    rw [← SiegelFourier.translate]
    have ha : ∀ x, D.coords (x*k) = (e.rotation u k)ᵀ * D.coords x * e.rotation u k :=
      fun x ↦ by rw [e.polynomial_coordinates,e.polynomial_coordinates,e.rotated]
    change B.compact (L.τ k.val _) x = _
    rw [D.pullback_matrix false a p k _ ha,map_smul,smul_apply,D.evaluate]
    rfl
  rw [he]
  exact (e.regular B hc hψ).mul_mem ((e.regular B hc hψ).algebraMap_mem _)
    (e.value_regular B hc hψ false _ _)

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
