import CombUnipotent.Analysis.NativeRallisSpectrumRange

/-! # Comparison of the two normalized inducing factors along a compact graph arc -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {Z : Sections R} (B : ScalarSection u (reciprocal ψ) Z)
  {n : ℕ} (D : Tube.Picture S n)

open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open Fischer.Motion Fischer.Variation
open Complex (I)


theorem norm_at_one {d : ℝ → ℂ} {w : ℂ} (hd : HasDerivAt d w 0) (h : d 0 = 1) :
    HasDerivAt (fun t ↦ (‖d t‖:ℂ)) (w.re : ℂ) 0 := by
  have h' := hd.norm_sq.sqrt (by simp [h])
  have hw : inner ℝ (1:ℂ) w = w.re := by
    change (w * conj 1).re = w.re
    rw [map_one,mul_one]
  have hw' : HasDerivAt (fun t ↦ ‖d t‖) w.re 0 := by
    simpa [Real.sqrt_sq (norm_nonneg _),h,hw] using h'
  exact hw'.ofReal_comp

variable (hs : Setup s xs q) (hc : s = .Cstar) (hr : xs.sum = 2*n)
    (hψ : u.frame.native.Natural ψ)

include hs hc hr hψ

theorem dual_ratio (hn : 0 < n) {t : u.frame.native.large} {d : ℂ}
    (he : u.frame.native.char ψ t = (‖d‖:ℂ)⁻¹ ^ n) :
    u.frame.native.char (reciprocal ψ) t = (‖d‖:ℂ) * u.frame.native.char ψ t := by
  have h₁ : (xs.sum : ℝ)/2 = n := by
    rw [hr,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have h₂ : ((xs.sum : ℝ) - 4 * parameter s)/2 = (xs.sum : ℝ)/2 - 1 := by
    rw [hc]
    norm_num [parameter]
    ring
  let z := ‖SiegelCharacter.determinant u.frame.native t‖
  have hz : z ≠ 0 := norm_ne_zero_iff.mpr ((Group.isUnit t).map _).ne_zero
  have hd : z = ‖d‖⁻¹ := by
    apply (pow_left_inj₀ (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)) hn.ne').mp
    apply Complex.ofReal_injective
    rw [SiegelCharacter.quaternion_char _ hs (Submodule.zero_mem _) hψ (.inl hc),h₁,
      Real.rpow_natCast,← Complex.ofReal_inv,← Complex.ofReal_pow] at he
    exact he
  unfold z at hd hz
  rw [SiegelCharacter.quaternion_dual _ hs (Submodule.zero_mem _) hψ (.inl hc),
    SiegelCharacter.quaternion_char _ hs (Submodule.zero_mem _) hψ (.inl hc),
    h₂,Real.rpow_sub_one hz,div_eq_mul_inv,hd,inv_inv,mul_comm,Complex.ofReal_mul]

theorem reciprocal_move (hn : 0 < n) (e : Y.X ≃L[ℂ] Z.X)
    (he : ∀ x, B.compact (e x) = S.compact x)
    {g : R.G} {x a : R.native.K} {d : ℂ}
    (ha : ∀ v, S.compact (Y.τ g v) x = (‖d‖:ℂ)⁻¹ ^ n * S.compact v a) (v : Y.X) :
    B.compact (Z.τ g (e v)) x = (‖d‖:ℂ) * S.compact (Y.τ g v) x := by
  obtain ⟨w,hw⟩ := SiegelCharacter.compact_constant S hψ.continuous (fun t ↦
    SiegelCharacter.scalar_is_real _ (SiegelCharacter.quaternion_real _ (.inl hc) hψ t)) 1
  obtain ⟨t,b,ht⟩ := u.frame.native.decompose (R.native.K.subtype x * g)
  have h := ha w
  rw [SiegelCharacter.compact_translate S ht,hw,hw,mul_one,mul_one] at h
  rw [SiegelCharacter.compact_translate B ht,he,
    SiegelCharacter.compact_translate S ht,dual_ratio hs hc hr hψ hn h,mul_assoc]
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
