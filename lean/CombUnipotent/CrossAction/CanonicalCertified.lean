import CombUnipotent.CrossAction.CanonicalTwoBlocks

/-! # Obtain the standard and basal comparisons from the ordinary root tables -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open LaurentPolynomial (invert)
open Table

variable {A B I : Type} [Fintype A] [Fintype B]
    {H : I → A → A → Ring} {K : I → B → B → Ring}
    {m : A ↪ B} {b : Table A} {t : Table B}

def Recursive.moves {d : A → ℕ} (p : Recursive m b t H K d)
    (a : Matched m b t H K) : Moves I m b t where
  base := Set.univ
  H := H
  K := K
  initial i _ := by simpa only [bar_seed,place_seed] using p.preserves a (seed i)
  columns := a.columns
  left i := (a.left i).commutes
  right i := (a.right i).commutes
  complete i := .start i (Set.mem_univ _)

namespace Simple

variable {C V W X G L J : Type} [Group G] [Group L] [Fintype C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X]
    {s s' : Basis A ℂ V} {r r' : Basis B ℂ W} {p p' : Basis C ℂ X}
    {ρ : Representation ℂ G V} {σ : Representation ℂ L W}
    {e : I → G} {f : J → L} {g : Table B} {z : Table C}
    {τ : Representation ℂ (G × L) X} {value : Ring →+* ℂ}
    {α β : I → ℂ} {γ δ : J → ℂ}
    {R : I → A → Simple A} {S : J → B → Simple B}
    {Z : I ⊕ J → C → Simple C} {u : A × B ↪ C} {d : A × B → ℕ}

/-- In the ordinary setting only root types, transforms and a recursion
on their neighbors need to be compared between the three tables. -/
def test (bad : Realizes b s s') (good : Realizes g r r') (target : Realizes z p p')
    (l : ∀ i, b.SelfDual (matrix R i)) (k : ∀ j, g.SelfDual (matrix S j))
    (tgt : ∀ j, z.SelfDual (matrix Z j))
    (same : ∀ a i, map u (product R S a i) = Z a (u i))
    (order : Recursive u (b.tensor g) z (matrix (product R S)) (matrix Z) d)
    (he : Subgroup.closure (Set.range e) = ⊤)
    (hf : Subgroup.closure (Set.range f) = ⊤)
    (left : Specializes s ρ e (matrix R) value α β)
    (right : Specializes r σ f (matrix S) value γ δ)
    (full : Specializes p τ (productGenerators e f) (matrix Z)
      value (Sum.elim α γ) (Sum.elim β δ)) :
    Test (I ⊕ J) u b g z s s' r r' p p' (Wreath.outer ρ σ) τ where
  bad := bad
  good := good
  target := target
  moves := order.moves (matched l k tgt same)
  e := productGenerators e f
  generates := generate_product he hf
  value := value
  α := Sum.elim α γ
  β := Sum.elim β δ
  source := by simpa only [Recursive.moves,matrix_product] using left.product right
  full := full

end Simple

end Canonical

end BMSZ.Counting.CrossAction
