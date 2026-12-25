import CombUnipotent.CountingProof.AParity

/-! # The right side of Counting Theorem 2.15 and its reduction to good parity -/

namespace BMSZ.TypeA
open Orbit

variable {xs g b : DualPart} {pq : Signs} {cv : Bool}

/-- Input rows are weakly decreasing and positive. The Boolean chooses
the cover. The output enumerates the paintings via their signed diagrams. -/
def unitaryList (cv : Bool) (xs : DualPart) (pq : Signs) : List SYD :=
  let p := required cv xs
  if Paired xs p then fixedList (parityRows xs p) (halfOther xs p).sum pq else []

def unitaryCount (cv : Bool) (xs : DualPart) (pq : Signs) :=
  (unitaryList cv xs pq).length

theorem unitaryList_nodup (cv : Bool) (xs : DualPart) (pq : Signs) :
    (unitaryList cv xs pq).Nodup := by
  simp only [unitaryList]
  split
  · exact (signedList_nodup _).filter _
  · simp

theorem unitaryList_split (hs : xs.SortedGE) (h : Split xs (required cv xs) g b) (pq : Signs) :
    unitaryList cv xs pq = fixedList g b.sum pq := by
  obtain ⟨hg,hb⟩ := h.unique hs
  simp [unitaryList,h.paired,hg,hb]

theorem thm_2_15 (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x)
    (h : Split xs (required cv xs) g b) (pq : Signs) :
    unitaryCount cv xs pq =
      Nat.card {u : UA (diagram g h.sortedG) // addPair (signature u.val) b.sum = pq} := by
  rw [unitaryCount,unitaryList_split hs h]
  exact fixedList_card h.sortedG (h.positive hp).1 _ _

theorem no_split (hs : xs.SortedGE) (h : ¬∃ g b, Split xs (required cv xs) g b) (pq : Signs) :
    unitaryCount cv xs pq = 0 := by
  rw [split_iff hs] at h
  simp [unitaryCount,unitaryList,h]

theorem thm_2_15_cover_odd (hs : xs.SortedGE) (ho : xs.sum%2 = 1) (pq : Signs) :
    unitaryCount true xs pq = 0 := by
  simp [unitaryCount,unitaryList,cover_odd hs ho]

theorem test_2_7 (hs : xs.SortedGE) (h : Split xs (required cv xs) g b)
    (hn : unitaryCount cv xs pq ≠ 0) : b.sum ≤ pq.1 ∧ b.sum ≤ pq.2 := by
  rw [unitaryCount,unitaryList_split hs h] at hn
  obtain ⟨E,he⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (Nat.pos_of_ne_zero hn))
  have ha := ((fixedList_mem h.sortedG _ _).mp he).2
  rw [← ha]
  simp [addPair]

def residual (pq : Signs) (m : ℕ) : Signs := (pq.1-m,pq.2-m)

theorem add_iff {u : Signs} {m : ℕ} (hp : m ≤ pq.1) (hq : m ≤ pq.2) :
    addPair u m = pq ↔ u = residual pq m := by
  simp only [addPair,residual,Prod.ext_iff]
  omega

theorem residual_size (h : Split xs (required cv xs) g b) (hn : pq.1 + pq.2 = xs.sum)
    (hp : b.sum ≤ pq.1) (hq : b.sum ≤ pq.2) :
    (residual pq b.sum).1 + (residual pq b.sum).2 = g.sum := by
  have := h.total
  simp only [residual]
  omega

theorem unitary_good (hs : xs.SortedGE) (hg : ∀ k ∈ xs, k%2 = required cv xs) (pq : Signs) :
    unitaryList cv xs pq = fixedList xs 0 pq := by
  have he : Split xs (required cv xs) xs [] :=
    ⟨hs,List.Pairwise.sortedGE (by simp),hg,by simp,glRaw_nil hs⟩
  exact unitaryList_split hs he pq

/-- Equality holds term by term before passing to cardinalities. -/
theorem thm_7_7_list (hs : xs.SortedGE) (h : Split xs (required cv xs) g b)
    (hp : b.sum ≤ pq.1) (hq : b.sum ≤ pq.2) :
    unitaryList cv xs pq = unitaryList cv g (residual pq b.sum) := by
  rw [unitaryList_split hs h,unitary_good h.sortedG h.required_good]
  have hz (u : Signs) : addPair u 0 = u := rfl
  simp only [fixedList,add_iff hp hq,hz]

theorem eq_7_15 (hs : xs.SortedGE) (h : Split xs (required cv xs) g b)
    (hp : b.sum ≤ pq.1) (hq : b.sum ≤ pq.2) :
    unitaryCount cv xs pq = unitaryCount cv g (residual pq b.sum) :=
  congrArg List.length (thm_7_7_list hs h hp hq)

/-- The shape from Example 2.14 of Counting. -/
theorem example_2_14 : unitaryCount false [5,3,1,1,1] (6,5) = 6 := by decide +kernel

/-- The same good part with two extra rows of length two. -/
theorem mixed : unitaryCount false [5,3,2,2,1,1,1] (8,7) = 6 := by decide +kernel

end BMSZ.TypeA
