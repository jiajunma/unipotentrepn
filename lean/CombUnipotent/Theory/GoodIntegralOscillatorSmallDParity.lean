import CombUnipotent.Theory.GoodIntegralOscillatorSmallDScalar

/-! # Parity of the compact weights for each real inducing character -/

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


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace SmallD

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem) (hd : P.s = .D) (hk : P.xs.sum = 2)

variable (j : Characters P.s)

def offset := if P.factors.ψ j = 1 then 1 else 2

theorem parity (m : ℤ) :
    (if P.factors.ψ j = 1 then (1:ℂ) else -1) = (-1:ℂ) ^ m ↔
      (m + 1) % 2 = offset P j % 2 := by
  unfold offset
  split
  · rcases Int.even_or_odd m with h|h
    · rw [h.neg_one_zpow,eq_self_iff_true,true_iff]
      have := Int.even_iff.mp h
      omega
    rw [h.neg_one_zpow]
    have := Int.odd_iff.mp h
    constructor
    · intro e
      norm_num at e
    omega
  rcases Int.even_or_odd m with h|h
  · rw [h.neg_one_zpow]
    have := Int.even_iff.mp h
    constructor
    · intro e
      norm_num at e
    omega
  rw [h.neg_one_zpow,eq_self_iff_true,true_iff]
  have := Int.odd_iff.mp h
  omega

include hd hk

theorem negative : ∃ a : P.R.native.K,
    a.val ∈ (plane P).large ∧ character P hd hk a = -1 := by
  obtain ⟨a,ha⟩ := onto P hd hk (z := -1) (by simp)
  refine ⟨a,((plane P).parabolic _).mpr fun x hx ↦ ?_,ha⟩
  change (rep P.R a.val).val x ∈ _
  rw [scalar (grade P hd) (symplectic P hd) (acts P hd hk a),ha]
  simpa using (plane P).X.neg_mem hx

theorem allowed (m : ℤ) :
    (∀ p : (plane P).large, ∀ hp : p.val ∈ P.R.native.K, (plane P).char (P.factors.ψ j) p =
      character P hd hk ⟨p.val,hp⟩ ^ m) ↔ (m+1) % 2 = offset P j % 2 := by
  rw [← parity P j m]
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := negative P hd hk
    have hw := h ⟨_,ha⟩ a.prop
    rw [compact_value P hd hk j _ a.prop] at hw
    simpa only [he] using hw
  intro h p hp
  rw [compact_value P hd hk j _ hp]
  rcases compact_real P hd hk p hp with ha|ha
  · simp [ha]
  rwa [ha]

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
