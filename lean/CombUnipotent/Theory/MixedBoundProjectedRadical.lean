import CombUnipotent.Theory.MixedBoundProjectedExpansion

/-! # Detecting all dependence relations on the set-theoretic support -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R)
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds.Weak

theorem vanish_power (p : Poly B.V) (hp : ∀ y ∈ zeroes B I, eval y p = 0) :
    ∃ n : ℕ, observed B I (p^n) = 0 := by
  have : FiniteDimensional ℂ B.V := Module.Finite.of_fg B.fg
  let c := Module.finBasis ℂ (Module.End ℂ B.V)
  have h : expansion c p ∈ (equations B I c.coord).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    rw [expansion_eval]
    exact hp _ (extension B I c z hz)
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  rw [← expanded_observation B I c,map_pow]
  exact (equations_iff B I _ _).mp hn

theorem dependence {r : ℕ} (a : Fin r → Coordinate B.V) (h : ¬ Dominant B I a) :
    ∃ p : MvPolynomial (Fin r) ℂ, p ≠ 0 ∧ p ∈ equations B I a := by
  unfold Dominant at h
  push Not at h
  obtain ⟨p,hp,hne⟩ := h
  obtain ⟨n,hn⟩ := vanish_power B I (rename a p) fun y hy ↦ by
    rw [eval_rename]
    exact hp y hy
  exact ⟨p^n,pow_ne_zero n hne,(equations_iff B I _ _).mpr (by rw [map_pow]; exact hn)⟩

end BMSZ.Theory.MixedBound
