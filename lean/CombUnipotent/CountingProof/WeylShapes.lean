import CombUnipotent.CountingProof.Count

/-! # Ordered and unordered bipartitions in Counting (8.9)–(8.13) -/

namespace DualPart.Weyl
open BMSZ.Orbit

variable {xs : DualPart} {γ : RootType} {u v : PPSet} {k : ℕ}

abbrev Pair := YoungDiagram × YoungDiagram

def forgetOrder (p : Pair) : Sym2 YoungDiagram := Sym2.mk p.1 p.2

theorem same_unordered {p q : Pair} :
    forgetOrder p = forgetOrder q ↔ p = q ∨ p = q.swap := by
  simp [forgetOrder,Prod.ext_iff]

/-- The ordered left diagram alone detects each primitive choice. -/
theorem detects (hu : u ∈ selections xs γ) (hv : v ∈ selections xs γ)
    (he : (shapes xs γ u).1 = (shapes xs γ v).1) : u = v := by
  have test {u v : PPSet} (hu : u ∈ selections xs γ)
      (he : (shapes xs γ u).1 = (shapes xs γ v).1) : u ⊆ v := by
    intro k hk
    by_contra hn
    have hp := (mem_primitivePairs _ _ _).mp (Finset.mem_powerset.mp hu hk)
    have ht := shapes_pair xs γ u k
    have ht := congrArg Prod.fst ht
    rw [he] at ht
    have ht := (congrArg Prod.fst (shapes_pair xs γ v k)).symm.trans ht
    cases ho : oddRows γ <;> simp [pairHeights,ho,hk,hn] at ht <;> omega
  exact Finset.Subset.antisymm (test hu he) (test hv he.symm)

theorem ordered_iff (hu : u ∈ selections xs γ) (hv : v ∈ selections xs γ) :
    shapes xs γ u = shapes xs γ v ↔ u = v :=
  ⟨fun he ↦ detects hu hv (congrArg Prod.fst he),fun he ↦ by rw [he]⟩

/-- Complementation of a primitive subset is relative to the given partition. -/
def compl (xs : DualPart) (w : PPSet) := primitivePairs xs .M \ w

theorem compl_selected (xs : DualPart) (w : PPSet) :
    compl xs w ∈ selections xs .M := Finset.mem_powerset.mpr Finset.sdiff_subset

theorem compl_invol (hu : u ∈ selections xs .M) : compl xs (compl xs u) = u :=
  Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hu)

theorem compl_free (hp : (primitivePairs xs .M).Nonempty) : compl xs u ≠ u := by
  obtain ⟨k,hk⟩ := hp
  intro he
  have hs : k ∈ compl xs u ↔ k ∈ u := by rw [he]
  simp [compl,hk] at hs

private theorem complement_column (h : GoodParity xs .M) (w : PPSet) (k : ℕ) :
    ((shapes xs .M (compl xs w)).1.colLen k,(shapes xs .M (compl xs w)).2.colLen k) =
      ((shapes xs .M w).2.colLen k,(shapes xs .M w).1.colLen k) := by
  have hl := shapes_pair xs .M (compl xs w) k
  have hr := congrArg Prod.swap (shapes_pair xs .M w k)
  apply hl.trans
  refine Eq.trans ?_ hr.symm
  have hp := mem_primitivePairs_of_goodParity h k
  simp [oddRows] at hp
  have hd := row_le xs (Nat.le_succ (RootType.M.pairStart k))
  by_cases hm : k ∈ primitivePairs xs .M
  · by_cases hw : k ∈ w <;> simp [compl,hm,hw,pairHeights,oddRows]
  · have he : row xs (RootType.M.pairStart k + 1) = row xs (RootType.M.pairStart k) := by
      exact le_antisymm hd (le_of_not_gt (mt hp.mpr hm))
    by_cases hw : k ∈ w <;> simp [compl,hm,hw,he,pairHeights,oddRows]

theorem complement_swap (h : GoodParity xs .M) (w : PPSet) :
    shapes xs .M (compl xs w) = (shapes xs .M w).swap := by
  apply Prod.ext
  · ext ⟨i,k⟩
    simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,
      (Prod.mk.inj (complement_column h w k)).1,Prod.fst_swap]
  · ext ⟨i,k⟩
    simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,
      (Prod.mk.inj (complement_column h w k)).2,Prod.snd_swap]

theorem unordered_M (h : GoodParity xs .M) (hu : u ∈ selections xs .M)
    (hv : v ∈ selections xs .M) :
    forgetOrder (shapes xs .M u) = forgetOrder (shapes xs .M v) ↔
      u = v ∨ u = compl xs v := by
  rw [same_unordered,← complement_swap h,ordered_iff hu hv,ordered_iff hu (compl_selected _ _)]

theorem diagonal_M (h : GoodParity xs .M) (hu : u ∈ selections xs .M) :
    (shapes xs .M u).1 = (shapes xs .M u).2 ↔ primitivePairs xs .M = ∅ := by
  have he := complement_swap h u
  constructor
  · intro hd
    have hf := detects (compl_selected xs u) hu ((congrArg Prod.fst he).trans hd.symm)
    exact Finset.not_nonempty_iff_eq_empty.mp fun hp ↦ compl_free hp hf
  · intro hp
    have hz := Finset.mem_powerset.mp hu
    rw [hp,Finset.subset_empty] at hz
    have : compl xs u = u := by simp [compl,hp,hz]
    rw [this] at he
    exact congrArg Prod.fst he

/-- D and D* have a distinguished orientation as soon as a good row remains. -/
theorem left_higher_D (h : OrbitInput xs .D) (hn : xs ≠ []) (u v : PPSet) :
    (shapes xs .D v).2.colLen 0 < (shapes xs .D u).1.colLen 0 := by
  have ht : 0 < row xs 1 := by
    rw [row,h.regular]
    cases xs with
    | nil => contradiction
    | cons x l => exact h.head_pos
  have hp := congrArg Prod.snd (shapes_pair xs .D v 0)
  have h₂ := row_le xs (show 1 ≤ 2 by decide)
  have h₃ := row_le xs (show 1 ≤ 3 by decide)
  rw [shapes_first_D]
  by_cases hw : 0 ∈ v <;>
    simp [pairHeights,oddRows,rightSlot,RootType.pairStart,hw] at hp <;> omega

theorem unordered_D (h : OrbitInput xs .D) (hu : u ∈ selections xs .D)
    (hv : v ∈ selections xs .D) :
    forgetOrder (shapes xs .D u) = forgetOrder (shapes xs .D v) ↔ u = v := by
  rw [same_unordered,ordered_iff hu hv]
  apply or_iff_left_iff_imp.mpr
  intro he
  by_cases hn : xs = []
  · subst xs
    have hz : primitivePairs [] .D = ∅ := by simp [primitivePairs,regular]
    simp [selections,hz] at hu hv
    exact hu.trans hv.symm
  · have hh := left_higher_D h hn u v
    rw [he] at hh
    exact (Nat.lt_irrefl _ hh).elim

end DualPart.Weyl
