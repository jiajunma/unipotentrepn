import CombUnipotent.Continuation.OnTheWall

/-! # The evaluation square of Counting Proposition 6.16 -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable {V' W' B B' U U' : Type}
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
  {X Y I T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Representation ℂ G V} {σ : Representation ℂ H V'}
  {τ : Representation ℂ (G × H) X}

namespace Evaluation
variable (b : Evaluation ρ B U W) (g : Evaluation σ B' U' W')
  (t : Evaluation τ I T Y)
  (f : (outer ρ σ).IntertwiningMap τ)

theorem prop_6_16 [Finite G] [Finite H] (hf : Function.Injective f)
    (hb : ∀ i j, ∃ k, f (b.basal i ⊗ₜ[ℂ] g.basal j) = t.basal k) :
    ∃! m : (W ⊗[ℂ] W') →ₗ[ℂ] Y,
      (∀ x, m (TensorProduct.map b.ev g.ev x) = t.ev (f x)) ∧
      Function.Injective m ∧
      ∃ j : U × U' → T, Function.Injective j ∧
        ∀ u v, m (b.irr u ⊗ₜ[ℂ] g.irr v) = t.irr (j (u,v)) := by
  let e := b.tensor g
  have he : ∀ u, ∃ i, f (e.basal (e.lift u)) = t.basal i := by
    rintro ⟨u,v⟩
    change ∃ i, f (b.basal.tensorProduct g.basal (b.lift u,g.lift v)) = t.basal i
    rw [Basis.tensorProduct_apply]
    exact hb _ _
  choose j hj using e.sends_irr t f hf he
  refine ⟨e.onWall t f,⟨e.commutes t f,e.onWall_injective t f hf,
    j,e.label_injective t f hf j hj,?_⟩,?_⟩
  · intro u v
    rw [← Basis.tensorProduct_apply]
    exact hj (u,v)
  · intro m hm
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.onto x
    exact (hm.1 y).trans (e.commutes t f y).symm

end Evaluation

end BMSZ.Counting.Continuation
