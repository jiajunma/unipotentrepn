import CombUnipotent.Cartans.EvenOrders

/-! # The full orthogonal inducing groups in Cartan coordinates -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Sum
variable {s r t u c d l : ℕ}

abbrev BadD (u l : ℕ) := badSource .D (u,(),l)
abbrev GoodD (t s r c d : ℕ) := datum .D (t,(s,r),(c,d))

abbrev DGood (t s r c d : ℕ) :=
  (((Doubled (Fin t) ⊕ Fin s) ⊕ Fin r) ⊕ Fin c) ⊕ Fin d

def goodLetters (t s r c d : ℕ) : DGood t s r c d ≃ CGood t (s+r) c d :=
  sumCongr (sumCongr ((sumAssoc _ _ _).trans (sumCongr (Equiv.refl _) finSumFinEquiv))
    (Equiv.refl _)) (Equiv.refl _)

def lettersD (t u c d l s r : ℕ) :
    CBad u l ⊕ DGood t s r c d ≃ LayoutAxes t u c d l (s+r) :=
  (sumCongr (Equiv.refl _) (goodLetters _ _ _ _ _)).trans (lettersC _ _ _ _ _ _)

def standardD (t u c d l s r : ℕ) : Packet s r (lettersD t u c d l s r) :=
  ⟨1,base _ _ _ _ _,by rintro ((⟨j,b⟩|y)|((((⟨i,b⟩|a)|w)|x)|z)) <;> rfl⟩

def factorsD (t u c d l s r : ℕ) :
    ((BadD u l).G × (GoodD t s r c d).G) ≃* Parts t u c d l s r where
  toFun x := (((x.2.1.1.1.1,x.2.1.2),x.2.2),(((x.1.1,x.1.2),x.2.1.1.1.2),x.2.1.1.2))
  invFun x := ((x.2.1.1.1,x.2.1.1.2),((((x.1.1.1,x.2.1.2),x.2.2),x.1.1.2),x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem sign_source (x : (BadD u l).G × (GoodD t s r c d).G) :
    sign _ _ _ _ false (includeFactors (factorsD t u c d l s r x)) =
      (BadD u l).χ x.1 * (GoodD t s r c d).χ x.2 := by
  change eta (joinPairs _ _ (x.2.1.1.1.1,x.1.1)) *
      (Wreath.factor true false x.2.1.1.1.2 * Wreath.factor true false x.2.1.1.2) =
    (eta x.1.1 * 1) * (eta x.2.1.1.1.1 * Wreath.factor true false x.2.1.1.1.2 *
      Wreath.factor true false x.2.1.1.2 * (1*1) * (1*1))
  rw [eta_joinPairs]
  ring

theorem embed_D (x : (BadD u l).G × (GoodD t s r c d).G) :
    block (lettersD t u c d l s r) ((BadD u l).incl x.1,(GoodD t s r c d).incl x.2) =
      incl (includeFactors (factorsD t u c d l s r x)) := by
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    obtain ⟨j,rfl⟩ := (lettersD t u c d l s r).surjective i
  · change (rename _ _).π _ = _
    rw [rename_perm]
    rcases j with (⟨j,b⟩|y)|((((⟨i,b⟩|a)|w)|q)|z) <;> try rfl
    · change inr (inl (inl (finSumFinEquiv (inl _)))) =
        inr (inl (inl ((rename finSumFinEquiv _).π (finSumFinEquiv (inl a)))))
      rw [rename_perm]
      rfl
    · change inr (inl (inl (finSumFinEquiv (inr _)))) =
        inr (inl (inl ((rename finSumFinEquiv _).π (finSumFinEquiv (inr w)))))
      rw [rename_perm]
      rfl
  · change (rename _ _).ε _ = _
    rw [rename_sign]
    rcases j with (⟨j,b⟩|y)|((((⟨i,b⟩|a)|w)|q)|z) <;> try rfl
    · change _ = (rename finSumFinEquiv (Roots.blocks (x.2.1.1.1.2,x.2.1.1.2))).ε (finSumFinEquiv (inl a))
      rw [rename_sign]
      rfl
    · change _ = (rename finSumFinEquiv (Roots.blocks (x.2.1.1.1.2,x.2.1.1.2))).ε (finSumFinEquiv (inr w))
      rw [rename_sign]
      rfl

def lineD (t u c d l s r : ℕ) : Line (Cross (CBad u l) (DGood t s r c d)) :=
  (lineOf (BadD u l) (inducing_inj .absent (.across true) (u,(),l))).prod
    (lineOf (GoodD t s r c d) (inducing_inj (.same false) (.same false) (t,(s,r),(c,d))))

def orderedD (t u c d l s r : ℕ) :
    Standard false (standardD t u c d l s r) (lineD t u c d l s r) :=
  ⟨rfl,rfl,factorsD t u c d l s r,embed_D,sign_source⟩

end BMSZ.Counting.CartanD
