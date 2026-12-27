import CombUnipotent.CrossAction.CanonicalPair

/-! # Generate all paired parameters from the two independent sets of initial vectors -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table

variable {A B C I J : Type} [Fintype A] [Fintype B]
    {H : I → A → A → Ring} {K : J → B → B → Ring}

variable {U : Set A} {V : Set B}

theorem Reached.second {y : B → Ring} (hy : Reached K V y) {i : A} (hi : i ∈ U) :
    Reached (steps H K) (U ×ˢ V) (pair (seed i) y) := by
  induction hy with
  | zero =>
    rw [show pair (seed i) (0 : B → Ring) = 0 by ext j : 1; exact mul_zero _]
    exact .zero
  | start j hj => rw [pair_seed]; exact .start _ ⟨hi,hj⟩
  | @add x y _ _ f g =>
    rw [show pair (seed i) (x+y) = pair (seed i) x + pair (seed i) y by
      ext j : 1; exact mul_add _ _ _]
    exact .add f g
  | @scale c x _ f =>
    rw [show pair (seed i) (c • x) = c • pair (seed i) x by
      ext j : 1; exact mul_left_comm _ _ _]
    exact .scale _ f
  | @cancel c x h _ f =>
    apply Reached.cancel c h
    rw [show c • pair (seed i) x = pair (seed i) (c • x) by
      ext j : 1; exact mul_left_comm _ _ _]
    exact f
  | move j _ f =>
    rw [← step_right (H := H)]
    exact .move _ f

theorem Reached.product {x : A → Ring} {y : B → Ring}
    (hx : Reached H U x) (hy : Reached K V y) :
    Reached (steps H K) (U ×ˢ V) (pair x y) := by
  induction hx with
  | zero =>
    rw [show pair (0 : A → Ring) y = 0 by ext j : 1; exact zero_mul _]
    exact .zero
  | start i hi => exact hy.second hi
  | @add x z _ _ f g =>
    rw [show pair (x+z) y = pair x y + pair z y by ext j : 1; exact add_mul _ _ _]
    exact .add f g
  | @scale c x _ f =>
    rw [show pair (c • x) y = c • pair x y by ext j : 1; exact mul_assoc _ _ _]
    exact .scale _ f
  | @cancel c x h _ f =>
    apply Reached.cancel c h
    rw [show c • pair x y = pair (c • x) y by ext j : 1; exact (mul_assoc _ _ _).symm]
    exact f
  | move i _ f =>
    rw [← step_left (K := K)]
    exact .move _ f

theorem reached_seed (g : ∀ i, Reached H U (seed i)) (k : ∀ j, Reached K V (seed j))
    (a : A × B) : Reached (steps H K) (U ×ˢ V) (seed a) := by
  obtain ⟨i,j⟩ := a
  rw [← pair_seed]
  exact (g i).product (k j)

end Canonical

end BMSZ.Counting.CrossAction
