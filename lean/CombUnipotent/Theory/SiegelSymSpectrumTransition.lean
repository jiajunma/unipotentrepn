import CombUnipotent.Theory.SiegelSymSpectrumHalf

/-! # The two signed derivative coefficients with zero-based indexing -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable {D : Picture B n} (T : Types D) {x y : Fin n → ℤ} {i : Fin n}
  {d : ℕ} (rows : D.Rows) (boosts : D.Boosts d)
open SiegelBarrier (rate)

theorem zero {V W : Submodule ℂ L.X} (hw : Simple L W) : Coefficient L V W 0 := by
  obtain ⟨w,h,h'⟩ := W.ne_bot_iff.mp hw.nonzero
  exact ⟨w,h,h',by simp⟩

include T rows boosts

theorem both (hx : Weight d x) (hy : Weight d y)
    (h : y i = x i + 2) (hs : ∀ j, j ≠ i → y j = x j) :
    Coefficient L (T.label (half d x)) (T.label (half d y)) (rate i x y) ∧
    Coefficient L (T.label (half d y)) (T.label (half d x)) (rate i y x) := by
  have hx' := SiegelSymSpectrum.ordered hx
  have hy' := SiegelSymSpectrum.ordered hy
  by_cases he : x i = i.val
  · have h₁ : rate i x y = 0 := by unfold rate; split <;> omega
    have h₂ : rate i y x = 0 := by unfold rate; split <;> omega
    rw [h₁,h₂]
    exact ⟨zero (T.simple _ hy'),zero (T.simple _ hx')⟩
  have hn : 2*half d x i + d - i.val ≠ 0 := by
    rw [← full,full_half hx]
    exact sub_ne_zero.mpr he
  have ha := arrows (adjacent hx hy h hs) hn
  refine ⟨enter T rows boosts false hx' hy' ha.1 _,?_⟩
  have hr := enter T rows boosts true (order hy') (order hx') ha.2 (rate i y x)
  simpa only [sign,ite_true,twice] using hr

theorem transition (hx : Weight d x) (hy : Weight d y)
    (h : y i = x i + 2 ∨ x i = y i + 2) (hs : ∀ j, j ≠ i → y j = x j) :
    Coefficient L (T.label (half d x)) (T.label (half d y)) (rate i x y) ∧
    Coefficient L (T.label (half d y)) (T.label (half d x)) (rate i y x) := by
  rcases h with h|h
  · exact both T rows boosts hx hy h hs
  exact (both T rows boosts hy hx h (fun j hj ↦ (hs j hj).symm)).symm

end Picture

end BMSZ.Theory.SiegelSymSpectrum
