import CombUnipotent.CrossAction.CanonicalProduct
import CombUnipotent.CrossAction.CanonicalFromFactors

/-! # Reduce Proposition 6.14 to the separate simple generators on the bad and good labels -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

variable {A B V W G L I J : Type} [Group G] [Group L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {s : Basis A ℂ V} {r : Basis B ℂ W}
    {ρ : Representation ℂ G V} {σ : Representation ℂ L W}
    {e : I → G} {f : J → L} {H : I → A → A → Ring} {K : J → B → B → Ring}
    {v : Ring →+* ℂ} {α β : I → ℂ} {γ δ : J → ℂ}

variable {C X : Type} [Fintype A] [Fintype B] [Fintype C]
    [AddCommGroup X] [Module ℂ X]
    {s' : Basis A ℂ V} {r' : Basis B ℂ W} {p p' : Basis C ℂ X}
    {b : Table A} {g : Table B} {t : Table C}
    {τ : Representation ℂ (G × L) X}
    {m : A × B ↪ C} {T : I ⊕ J → C → C → Ring}

/-- The affine changes on the two factors may be different. Each is
compared only with its corresponding family on the target. -/
def Test.ofFactors
    (bad : Realizes b s s') (good : Realizes g r r') (target : Realizes t p p')
    (u : Generation b H) (w : Generation g K) (dual : ∀ i, t.SelfDual (T i))
    (init : ∀ i ∈ u.base, ∀ j ∈ w.base, t.B (m (i,j)) = Table.seed (m (i,j)))
    (left : ∀ i a, place m (kronecker (H i) Table.seed a) = T (.inl i) (m a))
    (right : ∀ j a, place m (kronecker Table.seed (K j) a) = T (.inr j) (m a))
    (he : Subgroup.closure (Set.range e) = ⊤)
    (hf : Subgroup.closure (Set.range f) = ⊤)
    (l : Specializes s ρ e H v α β) (k : Specializes r σ f K v γ δ)
    (z : Specializes p τ (productGenerators e f) T v (Sum.elim α γ) (Sum.elim β δ)) :
    Test (I ⊕ J) m b g t s s' r r' p p' (Wreath.outer ρ σ) τ where
  bad := bad
  good := good
  target := target
  moves := .ofFactors u w init dual left right
  e := productGenerators e f
  generates := generate_product he hf
  value := v
  α := Sum.elim α γ
  β := Sum.elim β δ
  source := l.product k
  full := z

end Canonical

end BMSZ.Counting.CrossAction
