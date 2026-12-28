import CombUnipotent.Theory.GoodIntegralOscillatorSmallDTorus

/-! # The central rotation distinguishes the two inducing characters for every even size -/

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

namespace EvenSign

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem) (hd : P.s = .D)

open SmallD (ambient plane)

include hd in
theorem odd : Odd (finrank ℂ (nativeFrame (plane P)).X) := by
  have h : finrank ℂ (nativeFrame (plane P)).X = P.xs.sum - 1 := by
    refine (nativeFrame (plane P)).grade.finrank_eq.trans ?_
    change P.R.space.gradingSignature.1 = _
    rw [SiegelPowers.Signatures.rank P (.inr (.inl hd)),hd]
    rfl
  have he := P.setup.parity
  have hs := P.setup.size
  simp [hd] at he
  rw [h,Nat.odd_iff]
  omega

theorem minus : ∃ p : (plane P).large, p.val ∈ P.R.native.K ∧
    ∀ x, (rep P.R p.val).val x = -x := by
  let s : P.R.space.realGroup :=
    ⟨LinearEquiv.neg ℂ,⟨fun x y ↦ by simp,fun x ↦ by simp⟩⟩
  obtain ⟨a,ha⟩ := P.R.onto s
  have hw : rep P.R a = s := ha
  have ht : a ∈ (plane P).large := by
    apply ((plane P).parabolic a).mpr
    intro x hx
    change (rep P.R a).val x ∈ _
    rw [hw]
    exact (plane P).X.neg_mem hx
  refine ⟨⟨a,ht⟩,?_,?_⟩
  · change (rep P.R a).val ∈ P.R.space.compactGroup
    rw [hw]
    exact ⟨s.prop,fun x ↦ map_neg _ x⟩
  change ∀ x, (rep P.R a).val x = -x
  rw [hw]
  exact fun _ ↦ rfl

variable {p : (plane P).large} (h : ∀ x, (rep P.R p.val).val x = -x)

include hd h

theorem sign : SiegelCharacter.sign (plane P) p = -1 := by
  have he : (nativeFrame (plane P)).block (keeps (plane P) p) =
      (-1:ℂ) • (LinearMap.id : End ℂ (nativeFrame (plane P)).X) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [LinearMap.smul_apply,neg_one_smul]
    exact h x.val
  have hs : SiegelCharacter.determinant (plane P) p = -1 := by
    rw [← SiegelDistribution.block_det,he,LinearMap.det_smul,(odd P hd).neg_one_pow,
      LinearMap.det_id,mul_one]
  change SiegelCharacter.determinant (plane P) p / ‖SiegelCharacter.determinant (plane P) p‖ = _
  simp [hs]

theorem central (a : P.R.G) : a * p.val = p.val * a := by
  apply (P.family.phase P.factors.k).large.standard.faithful
    (by rw [ambient P hd]; decide)
  change rep P.R _ = rep P.R _
  rw [map_mul,map_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change (rep P.R a).val ((rep P.R p.val).val x) =
    (rep P.R p.val).val ((rep P.R a).val x)
  rw [h,h,map_neg]

end EvenSign
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
