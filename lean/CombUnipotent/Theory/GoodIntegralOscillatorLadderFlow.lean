import CombUnipotent.Theory.GoodIntegralOscillatorLadderDrift
import CombUnipotent.Theory.GoodIntegralCurve

/-! # Differentiating a real motion modulo the closed relations -/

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


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

structure Flow (N : Submodule ℂ (Model n)) (B : Frame n) (t : Fin n → ℝ) where
  p : ℝ → Coord n → Coord n
  zero : ∀ x, p 0 x = x
  diff : ∀ x r, HasDerivAt (fun s ↦ p s x) (velocity B t (p r x)) r
  action : ℝ → Model n → Model n
  apply : ∀ s u x, action s u x = u (p s x)
  continuous : ∀ u, Continuous fun s ↦ action s u
  congruent : ∀ s u, action s u - u ∈ N

namespace Flow

variable {N : Submodule ℂ (Model n)} {B : Frame n} {t : Fin n → ℝ} (F : Flow N B t)

theorem at_zero (u : Model n) : F.action 0 u = u := by
  ext x
  rw [F.apply,F.zero]

theorem weak (u : Model n) (L : Model n →L[ℂ] ℂ) (r : ℝ) :
    HasDerivAt (fun s ↦ L (F.action s u)) (L (F.action r (drift B t u))) r := by
  refine Directional.curve Kernel.point (fun _ _ h ↦ SchwartzMap.ext h)
    (F.continuous _) ?_ L r
  intro x s
  change HasDerivAt (fun r ↦ F.action r u x) (F.action s (drift B t u) x) s
  simp only [F.apply,drift_apply]
  exact (u.differentiable _).hasFDerivAt.comp_hasDerivAt s (F.diff x s)

include F

theorem vanishes (hN : IsClosed (N : Set (Model n))) (u : Model n) : drift B t u ∈ N := by
  have := Moment.separating_quotient hN
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  let H := L.comp N.mkQL
  have he : (fun s ↦ H (F.action s u)) = fun _ : ℝ ↦ H u := by
    funext s
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (congrArg L ((Submodule.Quotient.mk_eq_zero _).mpr
      (F.congruent s u))).trans (map_zero L)
  have hd := F.weak u H 0
  rw [he,F.at_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

end Flow

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
