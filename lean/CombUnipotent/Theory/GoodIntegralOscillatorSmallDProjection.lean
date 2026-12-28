import CombUnipotent.Theory.GoodIntegralOscillatorSmallDCenter

/-! # Coordinate projections are closed by the central sign for every even orthogonal input -/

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

open SiegelFrobenius (Space act)
open SiegelLength (project includeAt)
variable {p : (plane P).large} (h : ∀ x, (rep P.R p.val).val x = -x)
  (i j : Characters P.s)

include hd h

theorem scalar (x : (P.factors.series i).X) :
    (P.factors.series i).τ p.val x = (plane P).char (P.factors.ψ i) p • x := by
  let B := P.factors.normalized i
  apply B.inj
  ext a
  rw [← B.translate,← show (P.factors.series i).τ (P.R.native.K.subtype a * p.val) x =
    (P.factors.series i).τ (P.R.native.K.subtype a) ((P.factors.series i).τ p.val x) by
      rw [map_mul]; rfl,central P hd h,B.formula,map_smul,smul_apply,smul_eq_mul]

theorem opposite (hij : i ≠ j) :
    (plane P).char (P.factors.ψ j) p = -(plane P).char (P.factors.ψ i) p := by
  rw [SiegelCharacter.other _ (.inr hd) hij,SiegelCharacter.twist,MonoidHom.mul_apply,
    sign P hd h,mul_neg_one]

theorem split (x : SiegelFrobenius.Space P.factors) :
    act P.factors p.val x + (plane P).char (P.factors.ψ i) p • x =
      (2 * (plane P).char (P.factors.ψ i) p) • includeAt P.factors i (x i) := by
  let c := (plane P).char (P.factors.ψ i) p
  funext j
  change (P.factors.series j).τ p.val (x j) + c • x j =
    (2 * c) • Pi.single (M := fun t ↦ (P.factors.series t).X) i (x i) j
  rw [scalar P hd h]
  by_cases he : j = i
  · subst j
    rw [Pi.single_eq_same,two_mul,add_smul]
  rw [Pi.single_eq_of_ne he,opposite P hd h i j (Ne.symm he),smul_zero,neg_smul,neg_add_cancel]

omit h in
theorem coordinate : SiegelLength.Coordinate P := by
  intro _ i M hM
  obtain ⟨p,_,hp⟩ := minus P
  let c := (plane P).char (P.factors.ψ i) p
  have hn : 2 * c ≠ 0 := mul_ne_zero two_ne_zero
    (((Group.isUnit p).map ((plane P).char (P.factors.ψ i))).ne_zero)
  have e : (M.map (SiegelLength.project P.factors i).toLinearMap : Set _) =
      (includeAt P.factors i) ⁻¹' (M : Set _) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have he := M.add_mem (hM.2 p.val x hx) (M.smul_mem c hx)
      rw [split P hd hp i x] at he
      change (2*c) • includeAt P.factors i (x i) ∈ M at he
      change includeAt P.factors i (x i) ∈ M
      simpa only [inv_smul_smul₀ hn] using M.smul_mem (2*c)⁻¹ he
    intro hy
    exact ⟨_,hy,SiegelLength.left_inverse P.factors i y⟩
  rw [e]
  exact hM.1.preimage (includeAt P.factors i).continuous

end EvenSign
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
