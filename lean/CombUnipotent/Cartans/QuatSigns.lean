import CombUnipotent.Cartans.QuatStabilizers

/-! # The imaginary product on quaternionic Cartans -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Roots
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
  {K V : Type} [Group V] {s r k : ℕ}

theorem pair_sign (p : H T) :
    (∏ i, Quaternionic.direction (reorder _ p) i) = eta p := by
  rw [← Quaternionic.sign_product]
  change eta (reorder _ (reorder _ p)) = _
  rw [reorder_twice]

theorem sign_join (a : H I) (b : H J) :
    etaStar (joinPairs _ _ (a,b)) = etaStar a * etaStar b := by
  rw [etaStar_apply,etaStar_apply,etaStar_apply,Fintype.prod_sum_type]
  rfl

def imaginary (T : Type) [Fintype T] (χ : V →* ℂ) : H T × V →* ℂ := pairChar eta χ

theorem from_roots (χ : V →* ℂ) (w : H T × V) :
    imaginary T χ w = (∏ i, Quaternionic.direction (reorder T w.1) i) * χ w.2 := by
  rw [pair_sign]
  rfl

theorem sign_merge (χ : V →* ℂ) (x : H I × H J × V) :
    imaginary _ χ (merge x) = eta x.1 * (eta x.2.1 * χ x.2.2) := by
  change etaStar (joinPairs _ _ (reorder _ x.1,reorder _ x.2.1)) * χ x.2.2 = _
  rw [sign_join]
  change eta (reorder _ (reorder _ x.1)) * eta (reorder _ (reorder _ x.2.1)) * _ = _
  rw [reorder_twice,reorder_twice,mul_assoc]

abbrev CompactC (s r : ℕ) := SignedPerm (Fin s) × SignedPerm (Fin r)
abbrev Planes (s r : ℕ) := Fin s ⊕ Fin r

def signC (s r : ℕ) : CompactC s r →* ℂ :=
  pairChar (Wreath.factor true true) (Wreath.factor true true)

theorem compact_C (x : CompactC s r) :
    compactB (block finSumFinEquiv x) = signC s r x := compactB_blocks _ _

theorem compact_D (x : Perm (Fin k)) :
    compactSign (permute x) = ordinary true x := compact_sign _

theorem eta_sq (a : H T) : eta a * eta a = 1 := by
  rw [eta_apply,← prod_mul_distrib]
  simp [a.val.sq]

theorem signC_sq (x : CompactC s r) : signC s r x * signC s r x = 1 := by
  change (Wreath.factor true true x.1 * Wreath.factor true true x.2) *
    (Wreath.factor true true x.1 * Wreath.factor true true x.2) = _
  rw [mul_mul_mul_comm,compact_factor_sq,compact_factor_sq,one_mul]

theorem paired_sq (χ : V →* ℂ) (hχ : ∀ x, χ x * χ x = 1) (x : H I × H J × V) :
    imaginary _ χ (merge x) * imaginary _ χ (merge x) = 1 := by
  rw [sign_merge,mul_mul_mul_comm,mul_mul_mul_comm (eta x.2.1),eta_sq,eta_sq,hχ]
  simp

end BMSZ.Counting.CartanQ
