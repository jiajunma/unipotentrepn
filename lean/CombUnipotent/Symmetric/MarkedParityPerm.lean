import CombUnipotent.Symmetric.MarkedCrossWeight
import Mathlib.GroupTheory.Perm.ClosureSwap

/-! # The subgroup preserving the two residues of a doubled weight -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Equiv
open scoped Classical

variable {n : ℕ} (w : Fin n → ℤ)

def parityGroup : Subgroup (S n) where
  carrier := {g | ∀ i, w (g i) % 2 = w i % 2}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh i := (hg (h i)).trans (hh i)
  inv_mem' {g} hg i := by
    have h := hg (g.symm i)
    rw [g.apply_symm_apply] at h
    exact h.symm

theorem parity_mem (g : S n) : g ∈ parityGroup w ↔ ∀ i, w (g i) % 2 = w i % 2 := Iff.rfl

theorem parity_top {p : ℕ} (hw : Roots.Coset p w) : parityGroup w = ⊤ :=
  top_unique fun g _ i ↦ (hw (g i)).trans (hw i).symm

theorem parity_le {H : Subgroup (S n)}
    (h : ∀ i j, i < j → w i % 2 = w j % 2 → swap i j ∈ H) : parityGroup w ≤ H := by
  let T : Set (S n) := {g | g.IsSwap ∧ g ∈ H}
  have ht : Subgroup.closure T ≤ H := (Subgroup.closure_le _).mpr fun _ hg ↦ hg.2
  intro g hg
  apply ht
  apply (mem_closure_isSwap (S := T) (fun _ hx ↦ hx.1)).mpr
  refine ⟨Set.toFinite _, fun i ↦ ?_⟩
  by_cases he : i = g i
  · exact ⟨1, he⟩
  have hs : swap i (g i) ∈ H := by
    rcases lt_or_gt_of_ne he with hi | hi
    · exact h _ _ hi (hg i).symm
    · rw [swap_comm]
      exact h _ _ hi (hg i)
  exact ⟨⟨swap i (g i), Subgroup.subset_closure (show swap i (g i) ∈ T from
    ⟨⟨i, g i, he, rfl⟩, hs⟩)⟩, swap_apply_left i (g i)⟩

def evenLetter (i : Fin n) : Prop := w i % 2 = 0


theorem parity_iff (g : S n) :
    g ∈ parityGroup w ↔ ∀ i, evenLetter w i ↔ evenLetter w (g i) := by
  rw [parity_mem]
  simp only [evenLetter]
  exact ⟨fun h i ↦ by rw [h], fun h i ↦ by have := h i; omega⟩

theorem parity_range :
    (Perm.subtypeCongrHom (evenLetter w)).range = parityGroup w := by
  ext g
  rw [parity_iff]
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩ i
    change evenLetter w i ↔ evenLetter w (Perm.subtypeCongr u v i)
    by_cases hi : evenLetter w i
    · rw [Perm.subtypeCongr.left_apply u v hi]
      exact iff_of_true hi (u ⟨i, hi⟩).property
    · rw [Perm.subtypeCongr.right_apply u v hi]
      exact iff_of_false hi (v ⟨i, hi⟩).property
  · intro h
    let u : Perm {i // evenLetter w i} := g.subtypeEquiv h
    let v : Perm {i // ¬evenLetter w i} := g.subtypeEquiv fun i ↦ not_congr (h i)
    refine ⟨(u, v), Equiv.ext fun i ↦ ?_⟩
    change Perm.subtypeCongr u v i = g i
    by_cases hi : evenLetter w i
    · rw [Perm.subtypeCongr.left_apply u v hi]
      rfl
    · rw [Perm.subtypeCongr.right_apply u v hi]
      rfl

def parityEquiv :
    (Perm {i // evenLetter w i} × Perm {i // ¬evenLetter w i}) ≃* parityGroup w :=
  (MonoidHom.ofInjective (Perm.subtypeCongrHom_injective (evenLetter w))).trans
    (MulEquiv.subgroupCongr (parity_range w))

theorem parityEquiv_apply (u : Perm {i // evenLetter w i}) (v : Perm {i // ¬evenLetter w i}) :
    (parityEquiv w (u, v)).val = Perm.subtypeCongr u v := rfl

end BMSZ.Counting.Symmetric.Marked.Cartan
