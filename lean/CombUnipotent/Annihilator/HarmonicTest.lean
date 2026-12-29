import CombUnipotent.Annihilator.Harmonic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Invariant functionals on any stable polynomial domain -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Harmonic
open Module
open scoped Classical

variable {G E : Type} [AddCommGroup E]

def pull (v : E → E) : Module.End ℂ (E → ℂ) where
  toFun q := q ∘ v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Invariance can be checked on a subspace such as the functions of degree
at most d. This applies to evaluation at the origin after a constant
coefficient differential operator. Both left and right actions work. -/
theorem test [Fintype G] [Nonempty G] {r : G → E → E} {p : E → ℂ}
    (hp : Harmonic r p)
    (perm : ∀ g, ∃ e : G ≃ G, ∀ h, r g ∘ r h = r (e h))
    (V : Submodule ℂ (E → ℂ)) (sv : ∀ g, ∀ q ∈ V, q ∘ r g ∈ V)
    (x : E) (hx : (fun t ↦ p (x+t)) ∈ V) (one : (1 : E → ℂ) ∈ V)
    (L : Dual ℂ V) (hL : L ⟨1,one⟩ = 0)
    (inv : ∀ g (q : V), L ⟨q.val ∘ r g,sv g _ q.prop⟩ = L q) :
    L ⟨_,hx⟩ = 0 := by
  obtain ⟨f,hf⟩ := L.exists_extend
  let b := ∑ g, f.comp (pull (r g))
  have he (q : V) : b q.val = (Fintype.card G : ℂ) * L q := by
    dsimp only [b]
    rw [LinearMap.sum_apply]
    have e (g : G) : (f.comp (pull (r g))) q.val = L q :=
      (LinearMap.congr_fun hf ⟨_,sv g _ q.prop⟩).trans (inv g q)
    simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hz : b 1 = 0 := (he ⟨1,one⟩).trans (by rw [hL,mul_zero])
  have hi (g : G) (q : E → ℂ) : b (q ∘ r g) = b q := by
    obtain ⟨e,he⟩ := perm g
    dsimp only [b]
    rw [LinearMap.sum_apply,LinearMap.sum_apply]
    refine Fintype.sum_equiv e _ _ fun h ↦ ?_
    exact congrArg (fun y ↦ f (q ∘ y)) (he h)
  exact (mul_eq_zero.mp ((he ⟨_,hx⟩).symm.trans (hp x b hz hi))).resolve_left
    (by exact_mod_cast Fintype.card_ne_zero)

end BMSZ.Counting.Continuation.AV.Harmonic
