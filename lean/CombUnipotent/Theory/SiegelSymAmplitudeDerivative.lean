import CombUnipotent.Theory.SiegelSymVolumeFourth

/-! # Differentiating the fourth power without choosing a root -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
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
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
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
open GradeBasis
open SiegelCharacter (determinant sign)
open SiegelFrobenius (weight)
open SiegelGraph (Tangent)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}


def slope (k : ℕ) (m : ℤ) (v : ℂ) : ℂ :=
  ((m:ℂ) * (conj v - v) - (k:ℂ) * (v + conj v)) / 4

theorem slope_of_power {k : ℕ} {m : ℤ} {f d : ℝ → ℂ} {v : ℂ}
    (hf : f 0 = 1) (hd : d 0 = 1) (h : DifferentiableAt ℝ f 0)
    (hv : HasDerivAt d v 0)
    (he : ∀ t, f t^4 * (d t * conj (d t))^k = (conj (d t) / d t)^m) :
    HasDerivAt f (slope k m v) 0 := by
  have hc : HasDerivAt (fun t ↦ conj (d t)) (conj v) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hv
  have hd₀ : d 0 ≠ 0 := hd.trans_ne one_ne_zero
  have hl := (h.hasDerivAt.pow 4).fun_mul ((hv.mul hc).pow k)
  have hr := (hasDerivAt_zpow m _ (Or.inl
    (show ((fun t ↦ conj (d t)) / d) 0 ≠ 0 by simp [hd]))).comp 0 (hc.div hv hd₀)
  simp only [Pi.pow_apply,Pi.mul_apply,he] at hl
  have hs := hl.unique hr
  simp [hf,hd] at hs
  convert h.hasDerivAt using 1
  unfold slope
  linear_combination -hs / 4

end BMSZ.Theory.SiegelSymGeometry
