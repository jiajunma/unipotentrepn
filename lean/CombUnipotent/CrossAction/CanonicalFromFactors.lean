import CombUnipotent.CrossAction.CanonicalReach
import CombUnipotent.CrossAction.CanonicalSelfDual

/-! # Construct the intertwining test from local data on each factor -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table

variable {A B C I J : Type} [Fintype A] [Fintype B]
    {H : I → A → A → Ring} {K : J → B → B → Ring}

/-- Tests on a single module. Initial vectors need not have minimal rank
as long as their columns are known. -/
structure Generation (b : Table A) (H : I → A → A → Ring) where
  base : Set A
  fixed : ∀ i ∈ base, b.B i = seed i
  moves : ∀ i, b.SelfDual (H i)
  complete : ∀ i, Reached H base (seed i)

variable [Fintype C] {b : Table A} {g : Table B} {t : Table C}
    {m : A × B ↪ C} {T : I ⊕ J → C → C → Ring}

def Moves.ofFactors (u : Generation b H) (w : Generation g K)
    (init : ∀ i ∈ u.base, ∀ j ∈ w.base, t.B (m (i,j)) = seed (m (i,j)))
    (dual : ∀ i, t.SelfDual (T i))
    (left : ∀ i a, place m (kronecker (H i) seed a) = T (.inl i) (m a))
    (right : ∀ j a, place m (kronecker seed (K j) a) = T (.inr j) (m a)) :
    Moves (I ⊕ J) m (b.tensor g) t where
  base := u.base ×ˢ w.base
  H := steps H K
  K := T
  initial := by
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    change place m (pair (b.B i) (g.B j)) = t.B (m (i,j))
    rw [u.fixed i hi,w.fixed j hj,pair_seed,place_seed,init i hi j hj]
  columns i := by
    cases i with
    | inl i => exact left i
    | inr j => exact right j
  left i := (selfDual_steps u.moves w.moves i).commutes
  right i := (dual i).commutes
  complete := reached_seed u.complete w.complete

end Canonical

end BMSZ.Counting.CrossAction
