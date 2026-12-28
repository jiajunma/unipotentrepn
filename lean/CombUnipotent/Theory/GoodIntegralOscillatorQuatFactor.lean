import CombUnipotent.Theory.GoodIntegralOscillatorQuatRotations

/-! # Normalized parabolic factor of a rotated dilation in any quaternionic rank -/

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

open Rallis.Circle

variable {a b : R.native.K} {z : ℂ} (ha : Scalar R.space (rep R a.val) z)
  (hz : conj z * z = 1) (t : ℝ) (hb : Scalar R.space (rep R b.val) (turn z t))

include hs hc hr hψ ha hz hb in
theorem factor : ∃ p : u.frame.native.large, a.val * axis u hc t = p.val * b.val ∧
    u.frame.native.char ψ p = ((‖phase z t‖ : ℂ) ^ 2)⁻¹ ^ (r*r) := by
  let p : u.frame.native.large :=
    ⟨a.val * axis u hc t * b.val⁻¹,(u.frame.native.parabolic _).mpr fun x hx ↦ by
      change (rep R _).val x ∈ _
      rw [axis_block hc ha hz t hb hx]
      exact Submodule.smul_mem _ _ hx⟩
  refine ⟨p, (inv_mul_cancel_right _ _).symm,?_⟩
  rw [SiegelCharacter.quaternion_char _ hs (Submodule.zero_mem _) hψ (.inl hc),
    ← SiegelDistribution.block_det]
  have h : (nativeFrame u.frame.native).block (keeps u.frame.native p) =
      (‖phase z t‖ : ℂ)⁻¹ • (LinearMap.id : End ℂ (nativeFrame u.frame.native).X) :=
    LinearMap.ext fun x ↦ Subtype.ext (axis_block hc ha hz t hb x.prop)
  have hdim : finrank ℂ (nativeFrame u.frame.native).X = xs.sum :=
    (nativeFrame u.frame.native).grade.finrank_eq.trans (dimension (F := F) (k := k) hs hc)
  rw [h,LinearMap.det_smul,LinearMap.det_id,hdim,mul_one,hr,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast]
  rw [norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,Complex.ofReal_pow,
    Complex.ofReal_pow,Complex.ofReal_inv,pow_mul,pow_mul]
  simp only [inv_pow]

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
