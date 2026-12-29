import CombUnipotent.Annihilator.PrimeElement
import CombUnipotent.Annihilator.FactorIntersection

/-! # A primitive annihilator on a filtered subquotient is a layer annihilator
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall BMSZ.Theory.Annihilator
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R} {V W : Submodule ℂ M.V}
  {I : Type} {Y : I → Fibre R} {l : List I}

theorem primitive_layer (s : Series M Y V l) (hs : ∀ i, (Y i).Simple) (hn : N.Simple)
    (hw : ∀ b, ∀ w ∈ W, M.d b w ∈ W)
    (hj : ∀ a ∈ N.ann, ∀ x, M.d a x ∈ W)
    (ha : ∀ a, (∀ x ∈ V, M.d a x ∈ W) → a ∈ N.ann) :
    ∃ i ∈ l, (Y i).ann = N.ann := by
  induction s with
  | nil =>
    have := hn.1
    obtain ⟨v, hv⟩ := exists_ne (0 : N.V)
    have hz := mem.mp (ha 1 (by
      intro x hx
      change x = 0 at hx
      rw [hx, map_zero]
      exact W.zero_mem)) v
    rw [map_one, one_apply_eq_self] at hz
    exact (hv hz).elim
  | @add U V l i s le f ih =>
    by_cases h : ∀ a, (∀ x ∈ U, M.d a x ∈ W) → a ∈ N.ann
    · obtain ⟨j, hj', e⟩ := ih h
      exact ⟨j, List.mem_append_left _ hj', e⟩
    push Not at h
    obtain ⟨r, hr, hne⟩ := h
    have hi := factor_intersection f (hs i) hw hr (fun h ↦ hne (ha r h))
    refine ⟨i, List.mem_append_right _ List.mem_cons_self, le_antisymm ?_
      (factor_contains f hi _ hj)⟩
    intro a haa
    refine prime_element hn hne (fun b ↦ ha _ ?_)
    intro x hx
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    have hk := f.kills (b * a) ((Y i).ann.mul_mem_left b a haa) x hx
    rw [map_mul, mul_apply_eq_comp] at hk
    exact hr _ hk

end BMSZ.Counting.Continuation.AV.Composition
