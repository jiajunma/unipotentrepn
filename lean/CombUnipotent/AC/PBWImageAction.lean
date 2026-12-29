import CombUnipotent.AC.PBWImageSection

/-! # The Rees unit and letters on filtered sections -/

noncomputable section

namespace BMSZ.AC.Saturation.PBWImage
open Module Counting.Continuation AV Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open scoped Classical

variable {R A : Type} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]
  (B : Filtered R) (φ : R →ₐ[ℂ] A)

open Polynomial

theorem unit_section :
    sectionClass B φ 1 = Image.graded B φ (identity_symbol B) := by
  let q := (filtration B).maps φ.toLinearMap (Image.left B φ) (Image.equiv B φ)
  change (Image.levels B φ).lower.mkQ (sections B φ 1) =
    (Image.levels B φ).lower.mkQ (q.sections ((filtration B).pureSection 1 (identity_term B)))
  apply congrArg (Image.levels B φ).lower.mkQ
  apply Subtype.ext
  funext n
  change stream B φ 1 n = φ (if n = 1 then 1 else 0)
  cases n with
  | zero => exact (map_zero φ).symm
  | succ n =>
    change (1 : Polynomial A).coeff n = _
    simp [coeff_one]

theorem generator_section (a : Coordinate B.V) (p : FilteredRing B φ) :
    sectionClass B φ (generator B φ ((coordinates B).choose a) * p) =
      MvPolynomial.X (R := ℂ) a • sectionClass B φ p := by
  rw [(Image.levels B φ).X_smul,sectionClass,LinearMap.comp_apply,LinearMap.comp_apply,
    (Image.levels B φ).symbol_mk]
  apply congrArg (Image.levels B φ).lower.mkQ
  apply Subtype.ext
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    let x := φ ((coordinates B).choose a).val
    change (monomial 1 x * p.val).coeff n = x * stream B φ p n
    cases n with
    | zero =>
      rw [mul_coeff_zero,coeff_monomial_of_ne x (by decide : 0 ≠ 1),zero_mul,stream,mul_zero]
    | succ n => exact coeff_monomial_mul p.val 1 n x

def evaluation : Poly B.V →ₐ[ℂ] Fibre B φ :=
  letI := commRing B φ
  MvPolynomial.aeval (principal B φ ∘ (coordinates B).choose)

theorem evaluation_X (a : Coordinate B.V) :
    evaluation B φ (MvPolynomial.X a) = principal B φ ((coordinates B).choose a) := by
  let := commRing B φ
  exact MvPolynomial.aeval_X _ _

theorem evaluation_onto : Function.Surjective (evaluation B φ) := by
  let e := first B φ ∘ (coordinates B).choose
  have he : Function.Surjective e := (first_onto B φ).comp (coordinates B).choose_spec
  apply Rees.polynomial_onto (letters B φ) (unit B φ) (bracket B φ) e
  rw [Set.range_eq_univ.mpr he,Submodule.span_univ]

end BMSZ.AC.Saturation.PBWImage
