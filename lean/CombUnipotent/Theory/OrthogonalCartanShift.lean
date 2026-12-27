import CombUnipotent.Theory.OrthogonalCartanDiagonal
import CombUnipotent.Cartans.BSplit

/-! # The ordinary Weyl action and the translated split slots of Counting (4.5) -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open CartanB (SplitSlot Split)
variable {I : Type}

/-- Remove the algebraic power t^q with q the floor of m/2 from
sgn(t)^δ |t|^(m/2). -/
def reduced (δ : Bool) (m : ℤ) : SplitSlot where
  half := decide (m % 2 = 1)
  minus := if (m / 2) % 2 = 1 then !δ else δ

def slots (x : Param I) : Split I := fun i ↦ reduced (x.δ i) (x.twice i)

theorem weight_eq (δ : Bool) (m : ℤ) :
    ((m / 2 : ℤ) : ℂ) + (reduced δ m).weight = (m : ℂ)/2 := by
  by_cases hm : m % 2 = 1
  · have he : 2 * ((m / 2 : ℤ) : ℂ) + 1 = m := by exact_mod_cast (show 2 * (m / 2) + 1 = m by omega)
    norm_num [reduced,CartanB.SplitSlot.weight,hm]
    linear_combination he / 2
  have he : 2 * ((m / 2 : ℤ) : ℂ) = m := by exact_mod_cast (show 2 * (m / 2) = m by omega)
  norm_num [reduced,CartanB.SplitSlot.weight,hm]
  linear_combination he / 2

theorem negative (δ : Bool) (m : ℤ) :
    SplitSlot.turn (-1) (reduced δ m) = reduced δ (-m) := by
  apply SplitSlot.ext
  · simp only [SplitSlot.turn,reduced]
    exact decide_eq_decide.mpr (by omega)
  simp only [SplitSlot.turn,reduced,decide_eq_true_eq,and_true]
  split_ifs <;> first | rfl | exact Bool.not_not _ | omega

/-- The translated action flips the component bit exactly at the half
weights. This is compatible with inversion preserving sgn(t). -/
theorem translates {g : SignedPerm I} {x y : Param I} (h : Carries g x y) :
    Split.act g (slots x) = slots y := by
  funext j
  obtain ⟨i,rfl⟩ := g.π.surjective j
  rw [Split.at_image,slots,slots]
  obtain ⟨hd,ht⟩ := h i
  rw [hd]
  rcases g.signs i with hg|hg
  · rw [hg,one_mul,Int.cast_inj] at ht
    rw [ht,hg,SplitSlot.turn_one]
  rw [hg,neg_one_mul,← Int.cast_neg,Int.cast_inj] at ht
  rw [ht,hg,negative]

theorem value (δ : Bool) (m : ℤ) (u : ℤˣ) :
    (reduced δ m).value u * (u.val : ℂ) ^ (m / 2) =
      if δ then (u.val : ℂ) else 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simp [SplitSlot.value]
  by_cases h : (m / 2) % 2 = 1
  · have ht : (-1 : ℂ) ^ (m / 2) = -1 := (Int.odd_iff.mpr h).neg_one_zpow
    cases δ <;> simp [SplitSlot.value,reduced,h,ht]
  have ht : (-1 : ℂ) ^ (m / 2) = 1 := (Int.even_iff.mpr (by omega)).neg_one_zpow
  cases δ <;> simp [SplitSlot.value,reduced,h,ht]

def signUnit (t : ℝ) : ℤˣ := if 0 < t then 1 else -1

theorem signUnit_eq {t : ℝ} (ht : t ≠ 0) : ((signUnit t).val : ℂ) = GLPrincipal.sgn t := by
  rw [GLPrincipal.sgn_eq ht,signUnit]
  split <;> simp

/-- Exact reconstruction of the principal inducing character, including
the algebraic factor on the disconnected real points. -/
theorem term (x : Param I) (i : I) {t : ℝ} (ht : t ≠ 0) :
    GLPrincipal.term x i t =
      (slots x i).value (signUnit t) * (t : ℂ)^((x.twice i) / 2) *
        ((|t| : ℝ) : ℂ) ^ (slots x i).weight := by
  have ha : ((|t| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ht)
  have hs : ((signUnit t).val : ℂ) * ((|t| : ℝ) : ℂ) = (t : ℂ) := by
    rw [signUnit_eq ht,GLPrincipal.sgn,← Complex.ofReal_mul,div_mul_cancel₀ _ (abs_ne_zero.mpr ht)]
  rw [GLPrincipal.term,Param.ν,← weight_eq (x.δ i),Complex.cpow_add _ _ ha,
    Complex.cpow_intCast,← hs,mul_zpow,← mul_assoc,← mul_assoc,slots,value,signUnit_eq ht]

end BMSZ.Theory.OrthogonalCartan
