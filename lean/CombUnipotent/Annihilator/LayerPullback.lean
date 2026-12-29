import CombUnipotent.Annihilator.LayerPullOnto

/-! # The induced nonzero simple layer in a preimage
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {L M N : Fibre R} {U V : Submodule ℂ M.V}
    (f : L.V →ₗ[ℂ] M.V) (hf : ∀ a v, f (L.d a v) = M.d a (f v))

def pull_factor (g : Factor M N U V) (hs : N.Simple) (hn : ¬ V.comap f ≤ U.comap f) :
    Factor L N (U.comap f) (V.comap f) := by
  let j : V.comap f →ₗ[ℂ] V :=
    (f.comp (V.comap f).subtype).codRestrict V (fun y ↦ y.property)
  refine ⟨?_, g.q.comp j, pull_onto f hf g hs hn _ (fun _ ↦ rfl), ?_, ?_⟩
  · intro a y
    change f (L.d a y) ∈ V
    rw [hf]
    exact g.stable a (j y)
  · intro y
    exact g.kernel (j y)
  · intro a y
    refine Eq.trans ?_ (g.action a (j y))
    apply congrArg g.q
    exact Subtype.ext (hf a y)

end BMSZ.Counting.Continuation.AV.Composition
