import CombUnipotent.CrossAction.CanonicalPair

/-! # Test self-duality on the standard columns and lift it to the product -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table

variable {A B C I J : Type} [Fintype A] [Fintype B]
    {H : I → A → A → Ring} {K : J → B → B → Ring}

open LaurentPolynomial (invert)

namespace Table
variable {b : Table A} {g : Table B} {h : A → A → Ring} {k : B → B → Ring}

def SelfDual (b : Table A) (h : A → A → Ring) :=
  ∀ i, b.bar (h i) = act h (b.B i)

theorem bar_act (b : Table A) (h : A → A → Ring) (x : A → Ring) (i : A) :
    b.bar (act h x) i = ∑ k, invert (x k) * b.bar (h k) i := by
  simp only [act,bar,map_sum,map_mul,sum_mul,mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem act_bar (b : Table A) (h : A → A → Ring) (x : A → Ring) (i : A) :
    act h (b.bar x) i = ∑ k, invert (x k) * act h (b.B k) i := by
  simp only [act,bar,sum_mul,mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem SelfDual.commutes (h₀ : b.SelfDual h) (x : A → Ring) :
    b.bar (act h x) = act h (b.bar x) := by
  ext i : 1
  rw [bar_act,act_bar]
  exact sum_congr rfl fun k _ ↦ by rw [h₀ k]

theorem SelfDual.tensor (left : b.SelfDual h) (right : g.SelfDual k) :
    (b.tensor g).SelfDual (kronecker h k) := by
  intro i
  change (b.tensor g).bar (pair (h i.1) (k i.2)) =
    act (kronecker h k) (pair (b.B i.1) (g.B i.2))
  rw [bar_pair,act_pair,left _,right _]

theorem selfDual_seed (b : Table A) : b.SelfDual seed := by
  intro i
  rw [bar_seed,act_seed]

theorem selfDual_steps (left : ∀ i, b.SelfDual (H i)) (right : ∀ j, g.SelfDual (K j))
    (i : I ⊕ J) : (b.tensor g).SelfDual (steps H K i) := by
  cases i with
  | inl i => exact (left i).tensor g.selfDual_seed
  | inr j => exact b.selfDual_seed.tensor (right j)

omit [Fintype A] in
theorem bottom (b : Table A) {i : A} (hi : b.rank i = 0) : b.B i = seed i := by
  ext j : 1
  by_cases h : i = j
  · simp [seed,h,b.diag]
  simp [seed,h,b.lower i j (hi ▸ Nat.zero_le _) h]

end Table

end Canonical

end BMSZ.Counting.CrossAction
