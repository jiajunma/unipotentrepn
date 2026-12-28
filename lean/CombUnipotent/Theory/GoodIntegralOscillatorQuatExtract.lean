import CombUnipotent.Theory.GoodIntegralOscillatorQuatTrace

/-! # Separating the two central frequencies in the first derivative -/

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

namespace Quat

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) {r : ℕ} (hr : xs.sum = 2 * r)
  (hψ : u.frame.native.Natural ψ)

variable (V : Submodule ℂ L.X)

def wave (n : ℤ) (z : ℂ) := (z ^ 2) ^ n

theorem different (n : ℤ) : I ^ (n+1) ≠ I ^ (n-1) := by
  rw [zpow_add₀ Complex.I_ne_zero,zpow_sub₀ Complex.I_ne_zero,div_eq_mul_inv,zpow_one]
  apply mt (mul_left_cancel₀ (zpow_ne_zero n Complex.I_ne_zero))
  intro h
  have he := mul_inv_cancel₀ Complex.I_ne_zero
  rw [← h,Complex.I_mul_I] at he
  norm_num at he

include hs hc in
theorem separate (h : SiegelBarrier.Stable L V) {n : ℤ} {a b : ℂ}
    (hv : a • wave (n+1) + b • wave (n-1) ∈ traces B V) :
    a • wave (n+1) ∈ traces B V ∧ b • wave (n-1) ∈ traces B V := by
  obtain ⟨z,hz,hz'⟩ := Circle.square_root Complex.norm_I
  have ht : I ^ (n+1) • (a • wave (n+1)) + I ^ (n-1) • (b • wave (n-1)) ∈ traces B V := by
    convert closed B hs hc V h hv hz using 1
    ext t : 1
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,wave,mul_pow,hz',mul_zpow]
    ring
  have hw := (traces B V).sub_mem ht ((traces B V).smul_mem (I ^ (n-1)) hv)
  rw [smul_add,add_sub_add_right_eq_sub,← sub_smul] at hw
  have ha : a • wave (n+1) ∈ traces B V := by
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr (different n))] using
      (traces B V).smul_mem (I ^ (n+1) - I ^ (n-1))⁻¹ hw
  exact ⟨ha,((traces B V).add_mem_iff_right ha).mp hv⟩

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
