import CombUnipotent.Theory.GoodIntegralOscillatorSmallDTorus

/-! # Evaluation of both linear Siegel characters at rank one -/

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

include hd in
theorem basic : (plane P).Natural 1 := by
  obtain ⟨i,_,_,hi,_⟩ := SiegelCharacter.type_D P.factors hd
  have h := P.factors.natural i
  rw [hi] at h
  exact h

include hd hk

theorem scalar_value (p : (plane P).large) :
    (plane P).char (P.factors.ψ j) p =
      if P.factors.ψ j = 1 then (‖SiegelCharacter.determinant (plane P) p‖ : ℂ)
      else SiegelCharacter.determinant (plane P) p := by
  have hn := basic P hd
  have he : (plane P).char 1 p = (‖SiegelCharacter.determinant (plane P) p‖ : ℂ) := by
    rw [SiegelCharacter.scalar_is_real _ (by simp),
      SiegelCharacter.weight _ P.setup (Submodule.zero_mem _) hn,
      show (P.xs.sum : ℝ) / 2 = 1 by rw [hk]; norm_num,Real.rpow_one]
  split
  · rename_i h
    rw [h,he]
  rename_i h
  have hψ := (SiegelCharacter.alternatives (plane P) (.inr hd)
    (P.factors.natural j) hn).resolve_left h
  rw [hψ,SiegelCharacter.twist,MonoidHom.mul_apply,he]
  let d := SiegelCharacter.determinant (plane P) p
  have hd' : d ≠ 0 := ((Group.isUnit p).map (SiegelCharacter.determinant (plane P))).ne_zero
  change (‖d‖ : ℂ) * (d / ‖d‖) = d
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd'))]

theorem compact_value (p : (plane P).large) (hp : p.val ∈ P.R.native.K) :
    (plane P).char (P.factors.ψ j) p =
      if P.factors.ψ j = 1 then 1 else character P hd hk ⟨p.val,hp⟩ := by
  rw [scalar_value P hd hk,determinant_on_compact P hd hk p hp,unitary P hd hk,
    Complex.ofReal_one]

theorem compact_real (p : (plane P).large) (hp : p.val ∈ P.R.native.K) :
    character P hd hk ⟨p.val,hp⟩ = 1 ∨ character P hd hk ⟨p.val,hp⟩ = -1 := by
  have hw := (nativeFrame (plane P)).det_real (keeps _ p) hp
  have h := Complex.conj_mul' (character P hd hk ⟨p.val,hp⟩)
  rw [unitary P hd hk,Complex.ofReal_one,one_pow] at h
  change conj (character P hd hk ⟨p.val,hp⟩) = character P hd hk ⟨p.val,hp⟩ at hw
  rw [hw] at h
  exact mul_self_eq_one_iff.mp h

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
