import CombUnipotent.CountingProof.QuaternionicCount

/-! # An executable count for the full dual partition and real form

All six cases use the pairings of (2.9). For a valid input the result
is the cardinality of the indices in Corollary 8.7. Invalid inputs are
distinguished from valid real forms giving the empty family.
-/

namespace BMSZ.Counting
open Analysis (Kind)
open DualPart Orbit

variable {xs : DualPart} {s : Kind} {z : Signs} {i : Branch}

/-- Only row lengths occurring in the half of the bad part contribute. -/
def glProduct (xs : DualPart) (s : Kind) : ℕ :=
  if Bad.free s then (xs.dedup.map fun n ↦ xs.count n + 1).prod else 1

theorem glProduct_eq (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (s : Kind) :
    glProduct xs s = Bad.glCount xs s := by
  unfold glProduct Bad.glCount
  split
  · let A := (Finset.range (first xs)).image Nat.succ
    have sub : xs.toFinset ⊆ A := by
      intro k hk
      have hm := List.mem_toFinset.mp hk
      have hl := hp k hm
      have hu : k ≤ first xs := by
        cases xs with
        | nil => contradiction
        | cons x xs =>
          rcases List.mem_cons.mp hm with rfl|ht
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs.pairwise).1 _ ht
      exact Finset.mem_image.mpr ⟨k-1,Finset.mem_range.mpr (by omega),by omega⟩
    rw [← List.prod_toFinset _ (List.nodup_dedup xs),List.toFinset_dedup,
      Finset.prod_subset sub,Finset.prod_image Nat.succ_injective.injOn]
    intro j _ hj
    rw [List.count_eq_zero.mpr (mt List.mem_toFinset.mpr hj),zero_add]
  · rfl

def recursiveSpecial (xs : DualPart) (s : Kind) (z : Signs) : ℕ :=
  if s = .Cstar then Quaternionic.denseC xs z else viaRecurrence xs s z

theorem recursiveSpecial_eq (h : OrbitInput xs (root s)) (z : Signs) :
    recursiveSpecial xs s z = specialCount xs s z := by
  rw [viaRecurrence_eq h,recursiveSpecial]
  split
  · next he => subst s; exact (Quaternionic.countC_dense xs z).symm
  · rfl

/-- Read the primitive pairs of an already ordered list, avoiding a
normalization of the entire partition at every lookup. -/
def factor (xs : DualPart) (s : Kind) : ℕ :=
  if quaternionic s then 1 else
    2 ^ ((Finset.range xs.length).filter fun k ↦
      let j := (root s).pairStart k
      let a := xs.getD (j-1) 0
      let b := xs.getD j 0
      b < a ∧ (a-b)%2 = 0).card

theorem factor_eq (h : OrbitInput xs (root s)) : factor xs s = decorations xs s := by
  simp only [decorations,primitivePairs,row,h.regular,Nat.add_sub_cancel,factor]

/-- No enumeration of paintings, primitive subsets or signed diagrams. -/
def count (xs : DualPart) (s : Kind) (z : Signs) (i : Branch := .I) : ℕ :=
  let g := good xs s
  if Relevant xs s z i then glProduct (bad xs s) s *
    (factor g s * recursiveSpecial g s (reduced xs s z))
  else 0

theorem count_eq (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    count xs s z i = mixedCount xs s z i := by
  have hg : OrbitInput (good xs s) (root s) := h.good
  have hb : (bad xs s).SortedGE := h.gl_sorted
  dsimp only [count,mixedCount,goodCount]
  rw [glProduct_eq hb (fun k hk ↦ (h.gl k hk).1),factor_eq hg,recursiveSpecial_eq hg]

theorem count_spec (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    count xs s z i = Nat.card (Coherent h z i) :=
  (count_eq h z i).trans (mixedCount_eq h z i).symm

private theorem valid_iff (xs : DualPart) (s : Kind) (z : Signs) :
    (xs.SortedGE ∧ (∀ x ∈ xs, 0 < x) ∧
     xs.sum % 2 = (if root s = .C then 1 else 0) ∧
     (∀ k ∈ xs, k%2 = badParity (root s) → xs.count k % 2 = 0) ∧
     z.1 + z.2 = orbitDim xs (root s) ∧ RowOK s z) ↔
    DualOrbit xs (root s) ∧ Form xs s z := by
  constructor
  · rintro ⟨hs,hp,hd,hc,hm,hz⟩
    refine ⟨⟨hs,hp,hd,?_⟩,hm,hz⟩
    intro k hk
    by_cases hx : k ∈ xs
    · exact hc k hx hk
    · rw [List.count_eq_zero.mpr hx]
  · rintro ⟨h,f⟩
    exact ⟨h.sorted,h.positive,h.size,fun k _ ↦ h.pairs k,f.dimension,f.allowed⟩

instance validInput (xs : DualPart) (s : Kind) (z : Signs) :
    Decidable (DualOrbit xs (root s) ∧ Form xs s z) := by
  letI : Decidable (RowOK s z) := by unfold RowOK; split <;> infer_instance
  exact decidable_of_iff _ (valid_iff xs s z)

/-- A user-facing check for the orbit and real form. -/
def count? (xs : DualPart) (s : Kind) (z : Signs) (i : Branch := .I) : Option ℕ :=
  if DualOrbit xs (root s) ∧ Form xs s z then some (count xs s z i) else none

theorem count?_spec {n : ℕ} :
    count? xs s z i = some n ↔
      ∃ h : DualOrbit xs (root s), Form xs s z ∧ Nat.card (Coherent h z i) = n := by
  unfold count?
  split
  · next h =>
    rw [Option.some.injEq,count_spec h.1]
    exact ⟨fun he ↦ ⟨h.1,h.2,he⟩,fun ⟨_,_,he⟩ ↦ he⟩
  · next h =>
    exact ⟨fun he ↦ by contradiction,fun ⟨ho,hz,_⟩ ↦ (h ⟨ho,hz⟩).elim⟩

end BMSZ.Counting
