import CombUnipotent.CrossAction.CanonicalMoves

/-! # The two families of standard moves on the product of parameter sets -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table

variable {A B C I J : Type} [Fintype A] [Fintype B]
    {H : I → A → A → Ring} {K : J → B → B → Ring}

omit [Fintype A] [Fintype B] in
theorem pair_seed (i : A) (j : B) : pair (seed i) (seed j) = seed (i,j) := by
  ext ⟨k,l⟩ : 1
  by_cases e : i = k <;> by_cases f : j = l <;> simp [pair,seed,e,f]

def kronecker (h : A → A → Ring) (k : B → B → Ring) (i : A × B) :=
  pair (h i.1) (k i.2)

theorem act_seed (x : A → Ring) : act seed x = x := by
  ext i : 1
  rw [act,Finset.sum_eq_single i]
  · simp [seed]
  · intro j _ hj
    simp [seed,hj]
  simp

theorem act_pair (h : A → A → Ring) (k : B → B → Ring)
    (x : A → Ring) (y : B → Ring) :
    act (kronecker h k) (pair x y) = pair (act h x) (act k y) := by
  ext j : 1
  simp only [act,kronecker,pair,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl

def steps (H : I → A → A → Ring) (K : J → B → B → Ring) :
    I ⊕ J → A × B → A × B → Ring :=
  Sum.elim (fun i ↦ kronecker (H i) seed) (fun j ↦ kronecker seed (K j))

theorem step_left (i : I) (x : A → Ring) (y : B → Ring) :
    act (steps H K (.inl i)) (pair x y) = pair (act (H i) x) y := by
  rw [steps,Sum.elim_inl,act_pair,act_seed]

theorem step_right (j : J) (x : A → Ring) (y : B → Ring) :
    act (steps H K (.inr j)) (pair x y) = pair x (act (K j) y) := by
  rw [steps,Sum.elim_inr,act_pair,act_seed]

end Canonical

end BMSZ.Counting.CrossAction
