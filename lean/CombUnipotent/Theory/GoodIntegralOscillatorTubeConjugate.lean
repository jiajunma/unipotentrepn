import CombUnipotent.Theory.GoodIntegralOscillatorTubeCommon

/-! # The Laurent polynomial algebra is closed under conjugation -/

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

theorem conjugate_point (i : Slot (Fin n)) :
    (fun x ↦ conj (e.point u false x i)) ∈ e.regular B hc hψ := by
  have he : (fun x ↦ conj (e.point u false x i)) = fun x ↦ e.point u true x i := by
    funext x
    simp [point,star,map_ofNat]
  rw [he]
  exact e.point_regular B hc hψ true i

theorem conjugate_polynomial (p : Polynomials n) :
    (fun x ↦ conj (eval (e.point u false x) p)) ∈ e.regular B hc hψ := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact (e.regular B hc hψ).algebraMap_mem (conj c)
  | add p q hp hq => simp only [map_add]; exact (e.regular B hc hψ).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact (e.regular B hc hψ).mul_mem hp (e.conjugate_point B hc hψ i)

theorem regular_star {f : R.native.K → ℂ} (hf : f ∈ e.regular B hc hψ) :
    (fun x ↦ conj (f x)) ∈ e.regular B hc hψ := by
  obtain ⟨a,p,_,rfl⟩ := e.regular_section B hc hψ hf
  simp only [value,map_mul,map_zpow₀]
  exact (e.regular B hc hψ).mul_mem (e.power_regular B hc hψ true _)
    (e.conjugate_polynomial B hc hψ p)

theorem regular_orbit {f : R.native.K → ℂ} (hf : f ∈ e.regular B hc hψ) :
    Submodule.span ℂ (Set.range fun k x ↦ f (x*k)) ≤ (e.regular B hc hψ).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact e.regular_translate B hc hψ hf k

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
