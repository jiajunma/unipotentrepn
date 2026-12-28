import CombUnipotent.Theory.SiegelBoundaryBalanced

/-! # The phase of the actual distribution is a character -/

noncomputable section

namespace BMSZ.Theory.SiegelBoundary
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
  (D : Frame R.space) (ph : d.Phases)

theorem unit (g : R.G) : ‖SiegelSeed.phase d D g‖ = 1 := by
  rw [SiegelSeed.phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr (vacuum_ne d _))]

theorem phase_product {x y : R.G} (hx : Keeps D.X (rep R x)) (hy : Keeps D.X (rep R y)) :
    SiegelSeed.phase d D (x*y) = SiegelSeed.phase d D x * SiegelSeed.phase d D y := by
  obtain ⟨k,a⟩ := SiegelDistribution.aligned D d.D₀.howe d.D₀.basis
  have hp : Keeps D.X (rep R (x*y)) := by rw [map_mul]; exact hx.mul hy
  have hn := left_ne_zero_of_mul_eq_one (SiegelDistribution.gain_inv a hp)
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  rw [← SiegelDistribution.gain_phase a hp,SiegelDistribution.gain_mul a hx,
    norm_mul,Complex.ofReal_mul,mul_mul_mul_comm,
    ← SiegelDistribution.gain_phase a hx,← SiegelDistribution.gain_phase a hy]

include ph in
theorem symplectic (ht : R.sig.kind = .C) {g : R.G} (hg : Keeps D.X (rep R g)) :
    SiegelSeed.phase d D g ^ 2 = 1 := by
  apply phase_square d D ph _ hg
  intro x hk hx
  have hr : conj (gradeDet R.native.defining x) = gradeDet R.native.defining x :=
    D.det_real hx hk
  rw [compact_value d ph hk,ph.large.standard.line.det (.inl ht) x hk,map_zpow₀,hr]

end BMSZ.Theory.SiegelBoundary
