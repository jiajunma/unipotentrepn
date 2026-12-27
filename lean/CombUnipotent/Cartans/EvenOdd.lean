import CombUnipotent.Cartans.EvenCutSize
import CombUnipotent.Cartans.EvenOrientation

/-! # Which enlarged stabilizers contain an orientation-reversing element -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Roots
variable {t u s r c d l : ℕ} {T A B G I J U V : Type}

def Reverses [Fintype B] [Fintype G] (K : Subgroup (Cross B G)) := ∃ x : K, det x.val = -1

theorem good_parity (w : (GoodD t s r c d).G) :
    parity ((GoodD t s r c d).incl w) =
      parity w.1.1.1.2 * parity w.1.1.2 * parity w.1.2 * parity w.2 := by
  change parity (blocks (blocks (blocks (blocks (w.1.1.1.1.val,w.1.1.1.2),w.1.1.2),
    w.1.2),w.2)) = _
  simp only [blocks_parity,mem_even.mp (H_le w.1.1.1.1.property),one_mul]

theorem good_odd (t s r c d : ℕ) :
    (∃ w, parity ((GoodD t s r c d).incl w) = -1) ↔ 0 < s + r + c + d := by
  constructor
  · rintro ⟨w,hw⟩
    by_contra hn
    obtain rfl : s = 0 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : c = 0 := by omega
    obtain rfl : d = 0 := by omega
    rw [good_parity] at hw
    norm_num [parity_apply] at hw
  · intro hn
    by_cases hs : 0 < s
    · exact ⟨((((1,SignedPerm.flip ⟨0,hs⟩),1),1),1),by erw [good_parity]; simp⟩
    by_cases hr : 0 < r
    · exact ⟨((((1,1),SignedPerm.flip ⟨0,hr⟩),1),1),by erw [good_parity]; simp⟩
    by_cases hc : 0 < c
    · exact ⟨((((1,1),1),SignedPerm.flip ⟨0,hc⟩),1),by erw [good_parity]; simp⟩
    exact ⟨((((1,1),1),1),SignedPerm.flip (⟨0,by omega⟩ : Fin d)),by erw [good_parity]; simp⟩

theorem standard_odd (t u c d l s r : ℕ) :
    Reverses (standardD t u c d l s r).Stab ↔ 0 < s + r + c + d := by
  rw [(orderedD t u c d l s r).stabilizer,← good_odd t]
  have he (x : (BadD u l).G) (y : (GoodD t s r c d).G) :
      det ((lineD t u c d l s r).incl (x,y)) = parity ((GoodD t s r c d).incl y) := by
    change parity (blocks ((BadD u l).incl x,(GoodD t s r c d).incl y)) = _
    rw [blocks_parity,mem_even.mp (EvenSources.badD (u,(),l) x),one_mul]
  constructor
  · rintro ⟨⟨_,⟨x,y⟩,rfl⟩,h⟩
    exact ⟨y,(he x y).symm.trans h⟩
  · rintro ⟨y,hy⟩
    exact ⟨⟨_,(1,y),rfl⟩,(he 1 y).trans hy⟩

end BMSZ.Counting.CartanD
