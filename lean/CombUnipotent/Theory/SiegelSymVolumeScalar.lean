import CombUnipotent.Theory.SiegelSymVolumePhase

/-! # The fourth power of the full normalized inducing character -/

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


theorem char_fourth (hs : s = .B ∨ s = .D) (hψ : u.frame.native.Natural ψ)
    (p : u.frame.native.large) :
    u.frame.native.char ψ p ^ 4 = (‖u.frame.native.char ψ p‖ : ℂ)^4 := by
  let P := u.frame.native
  have he : P.char ψ = P.char 1 * ψ := (congrArg P.char (one_mul ψ)).symm.trans
    (SiegelCharacter.twist _ _ _)
  have h₁ : P.char ψ p ^ 4 = (‖P.char 1 p‖ : ℂ)^4 := by
    rw [he,MonoidHom.mul_apply,mul_pow,SiegelCharacter.fourth _ hs hψ,mul_one,
      SiegelCharacter.scalar_is_real _ (ψ := 1) (by simp),Complex.norm_of_nonneg (norm_nonneg _)]
  have h₂ := congrArg Norm.norm h₁
  rw [norm_pow,norm_pow,Complex.norm_of_nonneg (norm_nonneg _)] at h₂
  rw [h₁,← Complex.ofReal_pow,← h₂,Complex.ofReal_pow]

theorem scalar (hs : Setup s xs q) (hr : s = .B ∨ s = .D)
    (hψ : u.frame.native.Natural ψ) (p : u.frame.native.large) :
    u.frame.native.char ψ p ^ 4 = ((‖determinant u.frame.native p‖ : ℂ)^2)^xs.sum := by
  rw [char_fourth hr hψ,SiegelCharacter.weight _ hs (Submodule.zero_mem _) hψ,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,← pow_mul,
    ← Real.rpow_mul_natCast (norm_nonneg _)]
  rw [show ((xs.sum:ℝ) / 2 * (4:ℕ)) = ((2 * xs.sum:ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast]

end BMSZ.Theory.SiegelSymGeometry
