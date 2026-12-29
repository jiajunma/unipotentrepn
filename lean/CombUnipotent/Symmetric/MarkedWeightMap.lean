import CombUnipotent.Symmetric.MarkedLayout
import CombUnipotent.Symmetric.MarkedPeriods

/-!
# The integral change of coordinates and the periods of the actual torus

The real torus model stores z and the inverse conjugate of z on each pair.
Only the second linear eigenline needs to be dualized. Consequently the
induced lattice map adds a minus sign precisely on those axes.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Layout
open Equiv Sum Wreath.TypeD.Lines RealTorus
open scoped Classical

variable {n t s r : ℕ} {A : Type} {x : Marked n} {u : Bool} (e : x.Layout u t s r A)

def dual (u : Bool) : Axes t s r A → Bool
  | inl (_, b) => !u && b
  | inr _ => false

def changeSign (b : Bool) (v : ℤ) := if b then -v else v

theorem change_twice (b : Bool) (v : ℤ) : changeSign b (changeSign b v) = v := by
  cases b <;> simp [changeSign]

def weight : (Fin n → ℤ) ≃+ (Axes t s r A → ℤ) where
  toFun w j := changeSign (dual u j) (w (e.letter j))
  invFun w i := changeSign (dual u (e.letter.symm i)) (w (e.letter.symm i))
  left_inv w := by funext i; simp [change_twice]
  right_inv w := by funext j; simp [change_twice]
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, changeSign]
    split <;> simp [add_comm]

theorem weight_apply (w : Fin n → ℤ) (j : Axes t s r A) :
    e.weight w j = changeSign (dual u j) (w (e.letter j)) := rfl

theorem weight_twice (w : Fin n → ℤ) :
    e.weight (fun i ↦ 2 * w i) = RealTorus.twice (e.weight w) := by
  funext i
  rw [RealTorus.twice, weight_apply, weight_apply]
  unfold changeSign
  split <;> simp

variable (w : Fin n → ℤ)

theorem pair_weight (i : Fin t) : circleWeight (e.weight w) (inl i) =
    if u then w (e.letter (inl (i, false))) + w (e.letter (inl (i, true)))
    else w (e.letter (inl (i, false))) - w (e.letter (inl (i, true))) := by
  cases u <;> simp [circleWeight, weight_apply, dual, changeSign, sub_eq_add_neg]

theorem compact_weight (k : Fin s ⊕ Fin r) :
    circleWeight (e.weight w) (inr k) = w (e.letter (inr (inl k))) := rfl

theorem pair_even (a b : ℤ) :
    Even (if u then a + b else a - b) ↔ (Even a ↔ Even b) := by
  cases u
  · exact Int.even_sub
  · exact Int.even_add

theorem periodic_iff [Fintype A] : Periodic (e.weight w) ↔ x.circleTest u w := by
  rw [RealTorus.periodic_iff]
  constructor
  · intro h
    constructor
    · intro k hk
      obtain ⟨j, rfl⟩ := e.letter.surjective k
      rcases j with ⟨i, b⟩ | (c | a)
      · have he := h (inl i)
        rw [e.pair_weight, pair_even] at he
        rw [e.mate, pair_even]
        cases b
        · exact he
        · exact he.symm
      · exact (hk (e.compact c).2.1).elim
      · exact (hk (e.split a).2).elim
    · intro hu k hk
      obtain ⟨j, rfl⟩ := e.letter.surjective k
      rcases j with ⟨i, b⟩ | (c | a)
      · exact (e.moved i b hk).elim
      · exact h (inr c)
      · exact (Bool.false_ne_true ((e.split a).1.symm.trans hu)).elim
  · rintro ⟨hp, hs⟩ (i | c)
    · rw [e.pair_weight]
      have he := hp _ (e.moved i false)
      rw [e.pair] at he
      exact he
    · exact hs (e.compact c).1 _ (e.compact c).2.1

end BMSZ.Counting.Symmetric.Marked.Layout
