import CombUnipotent.Theory.SiegelDistributionMultiplier

/-! # The phase and the exact exponent in the stabilizer formula -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace SiegelSeed CompactFrame
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : Frame R.space} {k : K n} (a : Aligned D d.D₀.howe d.D₀.basis k)

variable {g : R.G}
include a

theorem gain_levi (hg : D.Levi (rep R g)) :
    gain d k g = vacuum d g / ‖vacuum d g‖ * ‖gain d k g‖ := by
  have h := amp_diagonal k _ _ (vertical a hg.1 _) (implemented d k g 1)
    (horizontal a hg.2 _)
  rw [vacuum,Oscillator.vacuum_eq,gain,
    amp_norm k _ _ (vertical a hg.1 _) (implemented d k g 1)]
  exact h

theorem gain_phase (hg : Keeps D.X (rep R g)) :
    gain d k g = SiegelSeed.phase d D g * ‖gain d k g‖ := by
  rw [← gain_slice a hg]
  exact gain_levi a (slice_levi D hg)

theorem gain_formula (hg : Keeps D.X (rep R g)) :
    gain d k g = SiegelSeed.phase d D g *
      ((‖LinearMap.det (D.block hg)‖ ^ ((S.sig.dim : ℝ)/2) : ℝ) : ℂ) := by
  rw [gain_phase a hg,gain_norm a hg,Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (norm_nonneg _)]
  ring_nf

theorem twisted (χ : UnitaryCharacter R.G) (hg : Keeps D.X (rep R g)) (v : Model n) :
    evaluation k (SiegelFrobenius.twisted d χ g v) =
      (χ.val g * SiegelSeed.phase d D g) *
      ((‖LinearMap.det (D.block hg)‖ ^ ((S.sig.dim : ℝ)/2) : ℝ) : ℂ) * evaluation k v := by
  change evaluation k (χ.val g • (d.ambient.atPoint (g,1)).op v) = _
  rw [map_smul,smul_eq_mul,applies a hg,gain_formula a hg,mul_assoc,mul_assoc,mul_assoc]

end BMSZ.Theory.SiegelDistribution
