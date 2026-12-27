import CombUnipotent.Cartans.RealParameterAdjacentCompact

/-! # The imaginary sign of a simple reflection in the full root system -/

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

omit [DecidableEq A] in
theorem no_compact_pair (x y : I) (h : Pair x y) : ¬ CompactAxis x := by
  obtain ⟨i,j,rfl,_⟩ := h
  simp [CompactAxis]

def axialProduct (q : SignedPerm (Axis t s r A)) (axial : Bool) :=
  if axial then axisProduct q else (1 : ℂ)

theorem adjacent_axis (axial : Bool) (h : adjacent o a b)
    (hp : positive = true → axial = false) :
    axialProduct (q * simpleSwap a b positive) axial * axialProduct q axial = 1 := by
  cases axial
  · simp [axialProduct]
  · have he : positive = false := by cases positive <;> simp_all
    simp only [axialProduct, ↓reduceIte, axisProduct, ← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    rw [new_sign q a b positive (adjacent_ne o a b h),he]
    simp [sign_sq]

theorem root_comparison (axial : Bool) (h : lastPair o a b positive)
    (hp : positive = true → axial = false) :
    (-1 : ℂ) ^ changes o (q * simpleSwap a b positive) q axial =
      if Long (RootTest.conjugation _ _ _ _) (-1) (q.π a) (q.π b)
        (rootCoefficient q a b positive) then -1 else 1 := by
  have hn := q.π.injective.ne (adjacent_ne o a b h.1)
  have hs := coefficient_sq q a b positive
  rw [changes_eq,orientation,orientation,mul_mul_mul_comm,mul_mul_mul_comm
    (longProduct o (q * simpleSwap a b positive)),adjacent_pair_product o q a b positive h,
    adjacent_long o q a b positive h.1]
  erw [adjacent_axis o q a b positive axial h.1 hp]
  simp only [imaginary_long hn hs,mul_one]
  by_cases hb : Pair (q.π a) (q.π b)
  · have hu := no_compact_pair _ _ hb
    rcases mul_self_eq_one_iff.mp hs with hh|hh <;> norm_num [hb,hu,hh]
  · simp [hb]

end BMSZ.Counting.CartanB.Langlands.Chamber
