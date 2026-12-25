import CombUnipotent.CountingProof.AEnumerate

/-! # The doubled bad part in unitary type, (2.6) and Lemma 7.6 -/

namespace BMSZ.TypeA
open Orbit

variable {xs g b : DualPart} {p : ℕ}

/-- The input p is the required parity, not a signature coordinate. -/
def Paired (xs : DualPart) (p : ℕ) : Prop :=
  ∀ k ∈ xs, k % 2 ≠ p → xs.count k % 2 = 0

instance (xs : DualPart) (p : ℕ) : Decidable (Paired xs p) := by
  unfold Paired
  infer_instance

theorem Paired.all (h : Paired xs p) (k : ℕ) (hk : k % 2 ≠ p) : xs.count k % 2 = 0 := by
  by_cases he : k ∈ xs
  · exact h k he hk
  rw [List.count_eq_zero.mpr he]

theorem paired_count : Paired xs p ↔ ∀ k, (other xs p).count k % 2 = 0 := by
  constructor
  · intro h k
    by_cases hk : k % 2 = p
    · have hn : k ∉ other xs p := by simp [other,hk]
      rw [List.count_eq_zero.mpr hn]
    · rw [other,List.count_filter (by simp [hk])]
      exact h.all k hk
  · intro h k _ hk
    have he := h k
    rw [other,List.count_filter (by simp [hk])] at he
    exact he

/-- Criterion (7.14) applied to the transposed bad diagram. -/
theorem lemma_7_6 (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (p : ℕ) :
    (∀ i, (diagram (other xs p) (other_sorted hs p)).rowLen i % 2 = 0) ↔ Paired xs p := by
  simp only [row_diagram,paired_count]
  constructor
  · intro he k
    cases k with
    | zero =>
      have hn : 0 ∉ other xs p := fun h ↦
        (Nat.lt_irrefl _) (hp _ (List.mem_filter.mp h).1)
      rw [List.count_eq_zero.mpr hn]
    | succ k =>
      have h := width_count (other xs p) k
      have := he k
      have := he (k+1)
      omega
  · intro he i
    have h := halfPairs_perm _ (other_sorted hs p) he
    rw [width,← h.countP_eq,List.countP_append]
    omega

/-- Decomposition (2.6), with the second part recorded once. -/
structure Split (xs : DualPart) (p : ℕ) (g b : DualPart) : Prop where
  sortedG : g.SortedGE
  sortedB : b.SortedGE
  good : ∀ k ∈ g, k%2 = p
  bad : ∀ k ∈ b, k%2 ≠ p
  merge : glRaw g b = xs

theorem Paired.split (hs : xs.SortedGE) (h : Paired xs p) :
    Split xs p (parityRows xs p) (halfOther xs p) where
  sortedG := parityRows_sorted hs p
  sortedB := halfOther_sorted hs p
  good _ hm := (mem_parityRows.mp hm).2
  bad _ hm := (mem_halfOther hm).2
  merge := decompose_parity hs h.all

theorem Split.paired (h : Split xs p g b) : Paired xs p := by
  intro k _ hk
  have hn : k ∉ g := fun h' ↦ hk (h.good k h')
  have he := (glRaw_perm g b).count_eq k
  rw [h.merge,List.count_append,List.count_append,List.count_eq_zero.mpr hn] at he
  omega

theorem Split.unique (hs : xs.SortedGE) (h : Split xs p g b) :
    parityRows xs p = g ∧ halfOther xs p = b :=
  unique_parity hs h.paired.all h.sortedG h.sortedB h.good h.bad h.merge

theorem split_iff (hs : xs.SortedGE) (p : ℕ) :
    (∃ g b, Split xs p g b) ↔ Paired xs p :=
  ⟨fun ⟨_,_,h⟩ ↦ h.paired,fun h ↦ ⟨_,_,h.split hs⟩⟩

theorem Split.total (h : Split xs p g b) : xs.sum = g.sum + 2 * b.sum := by
  rw [← h.merge,glRaw_sum]

theorem Split.positive (h : Split xs p g b) (hp : ∀ x ∈ xs, 0 < x) :
    (∀ x ∈ g, 0 < x) ∧ (∀ x ∈ b, 0 < x) := by
  rw [← h.merge] at hp
  have he (x : ℕ) : x ∈ glRaw g b ↔ x ∈ g ∨ x ∈ b := by
    rw [(glRaw_perm g b).mem_iff]
    simp
  exact ⟨fun x hx ↦ hp x ((he x).mpr (.inl hx)),fun x hx ↦ hp x ((he x).mpr (.inr hx))⟩

/-- Ordinary A has parity n and the cover has parity n+1. -/
def required (cover : Bool) (xs : DualPart) := (xs.sum + cover.toNat) % 2

theorem Split.required_good {cover : Bool} (h : Split xs (required cover xs) g b) :
    ∀ k ∈ g, k%2 = required cover g := by
  intro k hk
  have he := h.good k hk
  have := h.total
  unfold required at he ⊢
  omega

theorem cover_odd (hs : xs.SortedGE) (ho : xs.sum % 2 = 1) : ¬Paired xs (required true xs) := by
  intro hc
  have h := hc.split hs
  have he : ∀ y ∈ parityRows xs (required true xs), y%2 = 0 := by
    intro k hk
    rw [h.good k hk]
    simp [required,ho,Nat.add_mod]
  have aux (ys : DualPart) (hh : ∀ y ∈ ys, y%2 = 0) : ys.sum%2 = 0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.sum_cons]
      have := hh y List.mem_cons_self
      have := ih (fun k hk ↦ hh k (List.mem_cons_of_mem y hk))
      omega
  have := aux _ he
  have := h.total
  omega

end BMSZ.TypeA
