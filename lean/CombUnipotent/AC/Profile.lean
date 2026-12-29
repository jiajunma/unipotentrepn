import CombUnipotent.AC.Rows
import CombUnipotent.ClassicalDominance.Young

/-! # Power ranks of a list of rows and cancellation of common rows

The multiset can contain arbitrarily many zero rows. Keeping them lets a
single calculation cover a change in the number of Jordan blocks.
-/

noncomputable section
namespace BMSZ.AC.Rows
open Module Orbit Orbit.Levi

/-- Contribution of a multiset of row lengths to the rank of power j. -/
def residual (s : Multiset ℕ) (j : ℕ) := (s.map fun a ↦ a - j).sum

@[simp] theorem residual_zero (j : ℕ) : residual 0 j = 0 := by simp [residual]

@[simp] theorem residual_cons (s : Multiset ℕ) (x j : ℕ) :
    residual (x ::ₘ s) j = x - j + residual s j := by simp [residual]

@[simp] theorem residual_add (s t : Multiset ℕ) (j : ℕ) :
    residual (s+t) j = residual s j + residual t j := by simp [residual]

@[simp] theorem residual_pad (k j : ℕ) : residual (Multiset.replicate k 0) j = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [Multiset.replicate_succ, ih]

theorem residual_step (xs : List ℕ) (j : ℕ) :
    residual xs j = width xs j + residual xs (j+1) := by
  induction xs with
  | nil => simp [width]
  | cons x xs ih =>
    rw [← Multiset.cons_coe, residual_cons, residual_cons, ih, width_cons]
    split <;> omega

theorem width_rows (μ : YoungDiagram) (j : ℕ) : width μ.rowLens j = μ.colLen j := by
  have hv (i) : μ.rowLens.getD i 0 = μ.rowLen i := by
    simpa only [YoungDiagram.colLens, YoungDiagram.transpose_transpose,
      YoungDiagram.colLen_transpose] using μ.transpose.colLens_getD i
  have he (i) : i < width μ.rowLens j ↔ i < μ.colLen j := by
    rw [width_iff μ.rowLens_sorted, hv, ← YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_colLen]
  exact le_antisymm (le_of_not_gt fun h ↦ (lt_irrefl _) ((he _).mp h))
    (le_of_not_gt fun h ↦ (lt_irrefl _) ((he _).mpr h))

theorem residual_rows (μ : YoungDiagram) (j : ℕ) :
    residual μ.rowLens j = ranks μ.colLens j := by
  induction j with
  | zero => simp [residual, μ.sum_colLens_eq_card, μ.sum_rowLens_eq_card]
  | succ j ih =>
    rw [residual_step, width_rows, ranks_step, μ.colLens_getD] at ih
    exact Nat.add_left_cancel ih

variable {n : ℕ} {p q : Nat.Partition n} {o : Bool} {s t : Multiset ℕ}

theorem residual_parts (p : Nat.Partition n) (j : ℕ) :
    residual p.parts j = ranks (YoungDiagram.ofPartition p).colLens j := by
  exact (congrArg (fun s ↦ residual s j)
    (YoungDiagram.rowLens_ofPartition_eq_parts p).symm).trans (residual_rows _ _)

/-- Parity is only tested on positive lengths, even if the list is padded. -/
def pairedParts (o : Bool) (s : Multiset ℕ) :=
  ∀ k, 0 < k → single (!o) k → Even (s.count k)

theorem pairedParts.cancel (h : pairedParts o (s+t)) (hs : pairedParts o s) :
    pairedParts o t := by
  intro k hk hq
  have e := h k hk hq
  rw [Multiset.count_add, Nat.even_add] at e
  exact e.mp (hs k hk hq)

theorem map_split {I S : Finset ℕ} (h : I ⊆ S) (f : ℕ → ℕ) :
    S.val.map f = I.val.map f + (S \ I).val.map f := by
  have he : I.disjUnion (S \ I) Finset.disjoint_sdiff = S := by
    rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset h]
  exact (congrArg (fun U : Finset ℕ ↦ U.val.map f) he.symm).trans (Multiset.map_add _ _ _)

theorem padded_parts (p : Nat.Partition n) (S : Finset ℕ)
    (h : Finset.range (YoungDiagram.ofPartition p).rowLens.length ⊆ S) :
    ∃ k, S.val.map (row p) = p.parts + Multiset.replicate k 0 := by
  let μ := YoungDiagram.ofPartition p
  let I := Finset.range μ.rowLens.length
  have hI : I.val.map (row p) = p.parts := by
    rw [← YoungDiagram.rowLens_ofPartition_eq_parts p]
    unfold I
    rw [YoungDiagram.length_rowLens, Finset.range_val, Multiset.range, Multiset.map_coe]
    rfl
  have h0 : (S \ I).val.map (row p) = (S \ I).val.map (fun _ ↦ 0) := by
    apply Multiset.map_congr rfl
    intro i hi
    have hi' : i ∉ I := (Finset.mem_sdiff.mp hi).2
    by_contra hn
    apply hi'
    unfold I
    rw [Finset.mem_range, YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen]
    exact Nat.pos_of_ne_zero hn
  rw [map_split (I := I) h, hI, h0, Multiset.map_const']
  exact ⟨_, rfl⟩

/-- Isolate any selected rows, and keep the common remaining multiset.
Their admissibility follows by removing the active pairs in the smaller shape. -/
theorem split_parts (hp : allowed o p) (I : List ℕ) (hi : I.Nodup)
    (ha : pairedParts o (I.map (row p))) (h : ∀ k, k ∉ I → row p k = row q k) :
    ∃ R, pairedParts o R ∧
      (∀ j, residual (I.map (row p)) j + residual R j = residual p.parts j) ∧
      (∀ j, residual (I.map (row q)) j + residual R j = residual q.parts j) := by
  let F : Finset ℕ := ⟨I, hi⟩
  let S := F ∪ (Finset.range (YoungDiagram.ofPartition p).rowLens.length ∪
    Finset.range (YoungDiagram.ofPartition q).rowLens.length)
  have hF : F ⊆ S := Finset.subset_union_left
  obtain ⟨a, h₁⟩ := padded_parts p S (Finset.subset_union_left.trans Finset.subset_union_right)
  obtain ⟨b, h₂⟩ := padded_parts q S (Finset.subset_union_right.trans Finset.subset_union_right)
  let R := (S \ F).val.map (row p)
  have hr : (S \ F).val.map (row q) = R :=
    Multiset.map_congr rfl fun k hk ↦ (h k (show k ∉ F from
      (Finset.mem_sdiff.mp (show k ∈ S \ F from hk)).2)).symm
  rw [map_split hF] at h₁
  rw [map_split hF, hr] at h₂
  change (↑(I.map (row p)) : Multiset ℕ) + R = _ at h₁
  change (↑(I.map (row q)) : Multiset ℕ) + R = _ at h₂
  refine ⟨R, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · refine pairedParts.cancel ?_ ha
    rw [h₁]
    intro k hk hm
    simpa only [Multiset.count_add, Multiset.count_replicate, ite_eq_right hk.ne, add_zero] using hp k hm
  · rw [← residual_add, h₁, residual_add, residual_pad, add_zero]
  · rw [← residual_add, h₂, residual_add, residual_pad, add_zero]

end BMSZ.AC.Rows
