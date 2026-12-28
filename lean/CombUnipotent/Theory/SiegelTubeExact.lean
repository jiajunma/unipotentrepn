import CombUnipotent.Theory.SiegelTubeAxis

/-! # The residual comparison attains the full length -/

noncomputable section

namespace BMSZ.Theory.SiegelTube
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual
variable (P : SiegelProblem)
open GoodIntegral.OscillatorChoice.Rallis


attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2

/-- The lower bound needs only the exact sequence, nonvanishing of
the upper and lower vacuum vectors, and closed images. -/
theorem residual_chain (hc : P.s = .Cstar) (c : CW.ClosedRange) (h : P.Rallis) :
    Chain (SiegelResidual.factor P.factors).τ ⊥ ⊤ (P.xs.sum+1) := by
  have hu (i) : ∃ v : P.family.space i, v ≠ 0 := by
    obtain ⟨e⟩ := copy P.factors i (SiegelBoundary.upper P)
    refine ⟨SiegelRankOne.vector P.family i,fun he ↦ e.nonzero ?_⟩
    rw [he,map_zero]
  cases h with
  | direct he => exact (he hc).elim
  | residual _ Z _ f p hi hf hs he hp =>
    obtain ⟨L,⟨B⟩⟩ := GoodIntegral.Directional.reciprocal_exists (chart P.factors)
      (P.factors.natural _).continuous
    have hd (r) : ∃ v : Z.space r, v ≠ 0 := by
      obtain ⟨e⟩ := image P.factors Z B r (SiegelBoundary.lower P hc Z)
      exact ⟨gamma Z r,fun hz ↦ e.nonzero (by rw [hz,map_zero])⟩
    have h₁ := stage_chain f hu hi hf (closed_upper P.factors (c.upper P.factors))
    have h₂ := layer_chain (σ := row Z) p hd hs hp
    rw [he] at h₂
    have hx := concatenate h₁ h₂
    have hb : P.xs.sum % 2 = 0 := by simpa [hc] using P.setup.parity
    rwa [both_counts hc P.setup.size hb] at hx

theorem attained (d : Transitions P) (c : CW.ClosedRange) (h : LowerFamily.Tests P d.1) :
    Chain (SiegelResidual.factor P.factors).τ ⊥ ⊤ (P.xs.sum+1) :=
  residual_chain P d.1 c (rallis P d c h)

theorem exact_length (d : Transitions P) (c : CW.ClosedRange) (h : LowerFamily.Tests P d.1)
    (i : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series i).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ i) ≤ r := by
  refine ⟨fun e ↦ ?_,fun e _ hc ↦ (bounds P d i _ hc).trans e⟩
  rw [unique P d.1 i] at e
  simpa only [d.1,SiegelLength.width] using e _ (attained P d c h)

end BMSZ.Theory.SiegelTube
