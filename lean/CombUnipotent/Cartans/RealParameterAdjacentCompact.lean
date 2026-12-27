import CombUnipotent.Cartans.RealParameterAdjacentPair

/-! # The compact plane factor under an adjacent simple reflection -/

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
theorem slot_order (i j : Fin (s+r)) :
    ranked o q i < ranked o q j ↔ before o q (slot i) (slot j) :=
  order_iff (source_inj o q) i j

theorem compact_both (h : adjacent o a b) (ha : CompactAxis (q.π a))
    (hb : CompactAxis (q.π b)) :
    longProduct o (q * simpleSwap a b positive) * longProduct o q = -1 := by
  obtain ⟨i,hi⟩ := (slot_iff _).mpr ha
  obtain ⟨j,hj⟩ := (slot_iff _).mpr hb
  have hn : i ≠ j := by
    rintro rfl
    exact adjacent_ne o a b h (q.π.injective (hi.symm.trans hj))
  have he : ranked o (q * simpleSwap a b positive) * Equiv.swap i j = ranked o q := by
    apply reorder
    intro k
    rw [sourceRank,sourceRank,simple_preimage]
    by_cases hk : k = i
    · rw [hk,Equiv.swap_apply_left,hi,hj,symm_apply_apply,symm_apply_apply,
        Equiv.swap_apply_right]
    by_cases hl : k = j
    · rw [hl,Equiv.swap_apply_right,hi,hj,symm_apply_apply,symm_apply_apply,
        Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne hk hl]
    have hx : q.π.symm (slot k) ≠ a := fun h ↦ hk
      (slot_injective ((q.π.symm_apply_eq.mp h).trans hi.symm))
    have hy : q.π.symm (slot k) ≠ b := fun h ↦ hl
      (slot_injective ((q.π.symm_apply_eq.mp h).trans hj.symm))
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  rw [long_eq,long_eq,← he,map_mul,← mul_assoc,ordinary_sq,one_mul]
  change signC _ = _
  rw [signC_def, Perm.sign_swap hn]
  norm_num

theorem compact_other (h : adjacent o a b) (hn : ¬ (CompactAxis (q.π a) ∧ CompactAxis (q.π b))) :
    longProduct o (q * simpleSwap a b positive) * longProduct o q = 1 := by
  have he : longProduct o (q * simpleSwap a b positive) = longProduct o q := by
    apply prod_congr rfl
    intro j _
    apply prod_congr rfl
    intro i _
    have ht : ¬ Opposite (q.π a) (q.π b) (slot i) (slot j) := by
      rintro (⟨hi,hj⟩|⟨hj,hi⟩)
      · exact hn ⟨(slot_iff _).mp ⟨_,hi⟩,(slot_iff _).mp ⟨_,hj⟩⟩
      · exact hn ⟨(slot_iff _).mp ⟨_,hi⟩,(slot_iff _).mp ⟨_,hj⟩⟩
    simp only [comparePair_eq,slot_order,compare_order o q a b positive h ht]
  rw [he,long_eq,ordinary_sq]

theorem adjacent_long (h : adjacent o a b) :
    longProduct o (q * simpleSwap a b positive) * longProduct o q =
      if CompactAxis (q.π a) ∧ CompactAxis (q.π b) then -1 else 1 := by
  split
  · next h' => exact compact_both o q a b positive h h'.1 h'.2
  · next h' => exact compact_other o q a b positive h h'

end BMSZ.Counting.CartanB.Langlands.Chamber
