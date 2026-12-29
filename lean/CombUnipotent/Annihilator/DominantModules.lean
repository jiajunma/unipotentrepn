import CombUnipotent.Annihilator.OrbitLeading

/-! # The finite highest weight input to virtual tensor shifts

The module is a simple quotient in Verma normalization. Only its
weight basis enters the reduction. We place those weights in the
chosen intermediate lattice and use the actual tensor representatives.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV

open Module BMSZ.Theory
open Wall (Fibre)
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}

namespace Flag.Roots

/-- Finite highest weight theorem for dominant integral weights, with the
central character unrestricted. The Verma parameter is shifted by ρ. -/
def DominantModules (R : B.Roots) : Prop :=
  ∀ δ ∈ R.weightGroup, R.DominantWeight δ →
    ∃ M : Fibre D.U, R.IsSimpleQuotient (δ + R.rho) M ∧
      ∃ (n : ℕ) (e : Basis (Fin n) ℂ M.V) (w : Fin n → B.Weight) (j : Fin n),
        w j = δ ∧
        (∀ i, i ≠ j → ∃ l : List R.positive, l ≠ [] ∧ w i + (l.map Subtype.val).sum = δ) ∧
        ∀ (H : B.h) (i : Fin n), M.d (D.gen H.val) (e i) = w i H • e i

theorem Lattice.lower_mem (Q : R.Lattice) (δ : Q.Q) (β : B.Weight)
    (l : List R.positive) (e : β + (l.map Subtype.val).sum = δ.val) : β ∈ Q.Q := by
  have hsum : (l.map Subtype.val).sum ∈ R.rootLattice := by
    clear e
    induction l with
    | nil => exact R.rootLattice.zero_mem
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons]
      exact R.rootLattice.add_mem (AddSubgroup.subset_closure a.prop) ih
  rw [eq_sub_of_add_eq e]
  exact Q.Q.sub_mem δ.prop (Q.roots hsum)

/-- Pass from an actual highest weight eigenbasis to a triangular flag
over the same lattice, retaining multiplicities of all weights. -/
theorem DominantModules.weight_flag [Fintype R.weyl] (h : R.DominantModules)
    (q : Q.Q) (hr : R.RegularWeight q.val) (hd : R.DominantWeight q.val)
    (δ : Q.Q) (hδ : R.DominantWeight δ.val) :
    ∃ (M : Fibre D.U) (s : Multiset Q.Q), R.IsSimpleQuotient (δ.val + R.rho) M ∧
      WeightsOf (B := B) Q.Q M s ∧ s.count δ = 1 ∧
      ∀ β ∈ s, β ≠ δ →
        ∃ l : List R.positive, l ≠ [] ∧ β.val + (l.map Subtype.val).sum = δ.val := by
  obtain ⟨M, hM, n, e, w, j, hj, hl, he⟩ := h δ.val (Q.integral δ.prop) hδ
  have hm (i : Fin n) : w i ∈ Q.Q := by
    by_cases hi : i = j
    · rw [hi, hj]
      exact δ.prop
    obtain ⟨l, _, h⟩ := hl i hi
    exact Q.lower_mem δ _ l h
  let v : Fin n → Q.Q := fun i ↦ ⟨w i, hm i⟩
  have hj' : v j = δ := Subtype.ext hj
  refine ⟨M, Finset.univ.val.map v, hM, ⟨n, e, v, rfl, ?_⟩, ?_, ?_⟩
  · intro H i
    change M.d (D.gen H.val) (e i) - w i H • e i ∈ _
    rw [he, sub_self]
    exact Submodule.zero_mem _
  · have htop : Finset.univ.filter (fun i ↦ δ = v i) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun heq ↦ by rw [heq, hj']⟩
      by_contra hn
      obtain ⟨l, hne, hs⟩ := hl i hn
      have lt := R.pairing_drop (Q.integral q.prop) hr hd (w i) l hne
      rw [hs, show w i = δ.val from congrArg Subtype.val hi.symm] at lt
      exact lt_irrefl _ lt
    rw [Multiset.count_map, ← Finset.filter_val, htop]
    simp
  · intro β hβ hne
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hβ
    exact hl i (fun heq ↦ hne (by rw [heq, hj']))

end Flag.Roots

theorem Tensors.orbitCharacters_of_dominantModules (T : Tensors Q)
    (hg : RootGeometry R) (h : R.DominantModules) : OrbitCharacters T := by
  have := hg.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  obtain ⟨q, hq, hr, hd⟩ := hg.dominant 0
  rw [zero_add] at hr hd
  let v : Q.Q := ⟨q, Q.roots hq⟩
  apply T.orbitCharacters_of_leading v hr hd
  intro δ
  obtain ⟨u, hu⟩ := hg.hasDominant Q δ.val
  obtain ⟨M, s, _, hw, hc, hs⟩ := h.weight_flag v hr hd (Q.linear u δ) hu
  obtain ⟨f, _, hf⟩ := T.complete M s hw
  exact ⟨u, f, by rw [hf]; exact hc, by rw [hf]; exact hs⟩

end BMSZ.Counting.Continuation.AV
