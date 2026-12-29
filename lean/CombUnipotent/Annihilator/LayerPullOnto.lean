import CombUnipotent.Annihilator.LayerIntersection

/-! # Pull an irreducible quotient back to a stable preimage
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

theorem pull_onto {R : Type} [Ring R] [Algebra ℂ R] {L M N : Fibre R} {U V : Submodule ℂ M.V}
  (f : L.V →ₗ[ℂ] M.V) (hf : ∀ a v, f (L.d a v) = M.d a (f v))
  (g : Factor M N U V) (hs : N.Simple) (hn : ¬ V.comap f ≤ U.comap f)
  (q : V.comap f →ₗ[ℂ] N.V) (hq : ∀ y, q y = g.q ⟨f y, y.property⟩) :
  Function.Surjective q := by
  have h : q.range = ⊥ ∨ q.range = ⊤ := by
    apply hs.2 q.range
    rintro a _ ⟨y, rfl⟩
    refine ⟨⟨L.d a y, ?_⟩, ?_⟩
    · change f (L.d a y) ∈ V
      rw [hf]
      exact g.stable a ⟨f y, y.property⟩
    · rw [hq, hq]
      refine Eq.trans ?_ (g.action a ⟨f y, y.property⟩)
      apply congrArg g.q
      exact Subtype.ext (hf a y)
  rcases h with h | h
  · exfalso
    apply hn
    intro y hy
    have hz : q ⟨y, hy⟩ ∈ q.range := ⟨⟨y, hy⟩, rfl⟩
    rw [h, Submodule.mem_bot, hq] at hz
    exact (g.kernel ⟨f y, hy⟩).mp hz
  · exact LinearMap.range_eq_top.mp h

end BMSZ.Counting.Continuation.AV.Composition
