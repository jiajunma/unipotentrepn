import CombUnipotent.CrossAction.CanonicalGenerators
import CombUnipotent.CrossAction.CanonicalSelfDual
import CombUnipotent.CrossAction.CanonicalWall

/-! # Specialize the tensor product of standard modules using either generator family -/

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

theorem repr_seed (s : Basis A ℂ V) (v : Ring →+* ℂ) (i j : A) :
    s.repr (s i) j = v (Table.seed i j) := by
  by_cases h : i = j <;> simp [Table.seed,h]

theorem outer_on (ρ : Representation ℂ G V) (σ : Representation ℂ L W)
    (x : G) (y : L) (u : V) (w : W) :
    Wreath.outer ρ σ (x,y) (u ⊗ₜ[ℂ] w) = (ρ x u) ⊗ₜ[ℂ] (σ y w) := rfl

theorem Specializes.product (a : Specializes s ρ e H v α β)
    (b : Specializes r σ f K v γ δ) :
    Specializes (s.tensorProduct r) (Wreath.outer ρ σ)
      (productGenerators e f) (steps H K) v (Sum.elim α γ) (Sum.elim β δ) := by
  rintro (i|j) ⟨l,k⟩ ⟨m,n⟩ <;>
    simp only [Basis.tensorProduct_apply,productGenerators,Sum.elim_inl,Sum.elim_inr,
      outer_on,map_one,one_apply_eq_self,Basis.tensorProduct_repr_tmul_apply,
      steps,kronecker,← pair_seed,pair,map_mul]
  · rw [a,repr_seed r v]
    ring
  rw [b,repr_seed s v]
  ring

end Canonical

end BMSZ.Counting.CrossAction
