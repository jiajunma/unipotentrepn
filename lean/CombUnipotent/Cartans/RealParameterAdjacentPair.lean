import CombUnipotent.Cartans.RealParameterAdjacentSign

/-! # The complex pair factor under an adjacent simple reflection -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots OAI.Saxl
variable {m n : ℕ}

open RootTest
variable {t s r : ℕ} {A : Type}
  (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Axis t s r A))

local notation "I" => Axis t s r A

variable [DecidableEq A] (a b : Axis t s r A) (positive : Bool)

def exchanges (x y : I) (i : Fin t) :=
  Opposite x y (.inl (i,false)) (.inl (i,true))

omit [DecidableEq A] in
theorem exchange_iff (x y : I) : (∃ i, exchanges x y i) ↔ Pair x y := by
  constructor
  · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨i,false,rfl,rfl⟩
    · exact ⟨i,true,rfl,rfl⟩
  · rintro ⟨i,_|_,rfl,rfl⟩
    · exact ⟨i,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨i,Or.inr ⟨rfl,rfl⟩⟩

omit [DecidableEq A] in
theorem exchange_unique (x y : I) (i j : Fin t) (hi : exchanges x y i)
    (hj : exchanges x y j) : i = j := by
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [exchanges,Opposite] at hj <;> exact hj.symm

theorem pair_change (h : lastPair o a b positive) (i : Fin t) :
    sign (paired o (q * simpleSwap a b positive) i) * sign (paired o q i) =
      if exchanges (q.π a) (q.π b) i then -rootCoefficient q a b positive else 1 := by
  split
  · next he =>
    have hd := sum_changed o q a b positive h.1
    rcases he with ⟨hi,hj⟩|⟨hi,hj⟩
    · rw [← hi,← hj] at hd
      exact hd
    · rw [← hi,← hj,swap_direction _ _ (by simp),swap_direction o q (by simp)] at hd
      exact hd
  · next he =>
    rw [paired,paired,sum_unchanged o q a b positive h (by simp) he,sign_sq]

theorem adjacent_pair_product (h : lastPair o a b positive) :
    pairProduct o (q * simpleSwap a b positive) * pairProduct o q =
      if Pair (q.π a) (q.π b) then -rootCoefficient q a b positive else 1 := by
  rw [pairProduct,pairProduct,← prod_mul_distrib]
  simp_rw [pair_change o q a b positive h]
  rw [prod_ite_one _ _ (fun i _ j _ ↦ exchange_unique _ _ i j)]
  simp only [mem_univ,true_and,exchange_iff]

end BMSZ.Counting.CartanB.Langlands.Chamber
