import CombUnipotent.CrossAction.CanonicalRowTest
import CombUnipotent.CrossAction.CanonicalComparison

/-! # Combine the two ordinary root tables before taking the specialized action -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table
namespace Simple

variable {A B C I J : Type}
    {R : I → A → Simple A} {S : J → B → Simple B}
    {Z : I ⊕ J → C → Simple C} {m : A × B ↪ C}

def first (y : B) : A ↪ A × B := ⟨fun x ↦ (x,y), fun _ _ h ↦ congrArg Prod.fst h⟩
def second (x : A) : B ↪ A × B := ⟨fun y ↦ (x,y), fun _ _ h ↦ congrArg Prod.snd h⟩

def product (R : I → A → Simple A) (S : J → B → Simple B) (s : I ⊕ J)
    (i : A × B) : Simple (A × B) :=
  Sum.elim (fun k ↦ map (first i.2) (R k i.1)) (fun k ↦ map (second i.1) (S k i.2)) s

theorem place_first (x : A → Ring) (y : B) :
    place (first y) x = pair x (seed y) := by
  apply place_ext
  · intro i
    change x i * seed y y = _
    simp [seed]
  rintro ⟨i,j⟩ h
  have e : y ≠ j := fun he ↦ h ⟨i,Prod.ext rfl he⟩
  simp [pair,seed,e]

theorem place_second (x : A) (y : B → Ring) :
    place (second x) y = pair (seed x) y := by
  apply place_ext
  · intro i
    change seed x x * y i = _
    simp [seed]
  rintro ⟨i,j⟩ h
  have e : x ≠ i := fun he ↦ h ⟨j,Prod.ext he rfl⟩
  simp [pair,seed,e]

theorem matrix_product (R : I → A → Simple A) (S : J → B → Simple B) :
    matrix (product R S) = steps (matrix R) (matrix S) := by
  funext s i
  rcases i with ⟨x,y⟩
  cases s with
  | inl k =>
    change column (first y x) (map (first y) (R k x)) = pair (column x (R k x)) (seed y)
    rw [← mapped,place_first]
  | inr k =>
    change column (second x y) (map (second x) (S k y)) = pair (seed x) (column y (S k y))
    rw [← mapped,place_second]

variable [Fintype A] [Fintype B] [Fintype C] {b : Table A} {g : Table B} {t : Table C}

theorem matched (l : ∀ i, b.SelfDual (matrix R i)) (r : ∀ j, g.SelfDual (matrix S j))
    (z : ∀ k, t.SelfDual (matrix Z k))
    (same : ∀ s i, map m (product R S s i) = Z s (m i)) :
    Matched m (b.tensor g) t (matrix (product R S)) (matrix Z) where
  columns s i := by rw [matrix,mapped,same,matrix]
  left s := by rw [matrix_product]; exact selfDual_steps l r s
  right := z

end Simple

end Canonical

end BMSZ.Counting.CrossAction
