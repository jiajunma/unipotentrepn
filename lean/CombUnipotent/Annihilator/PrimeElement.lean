import CombUnipotent.Annihilator.SimpleCyclic
import CombUnipotent.Cartans.RealParameterComposition

/-! # An elementwise test for a primitive ideal
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall BMSZ.Theory.Annihilator
open scoped Classical

theorem prime_element {R : Type} [Ring R] [Algebra ℂ R] {N : Fibre R}
    (h : N.Simple) {r a : R} (hr : r ∉ N.ann) (ha : ∀ b, r * (b * a) ∈ N.ann) :
  a ∈ N.ann := by
  refine mem.mpr (fun x ↦ ?_)
  by_contra hax
  apply hr
  refine mem.mpr (fun y ↦ ?_)
  obtain ⟨b, hb⟩ := StringOperator.simple_cyclic N.d h.2 _ hax y
  have hzero := mem.mp (ha b) x
  simp only [map_mul, mul_apply_eq_comp] at hzero
  rw [← hb]
  exact hzero

end BMSZ.Counting.Continuation.AV.Composition
