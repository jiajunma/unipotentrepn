import CombUnipotent.AC.Moves
import CombUnipotent.AC.Orbit
import CombUnipotent.Orbit.ComplexPartition
import CombUnipotent.Orbit.Levi

/-! # From matrix ranks to the classical dominance cover problem

Take only the first k rows. Their total size is the minimum of k*j plus the
rank of the j-th power. The column directly after the k-th row cut attains
this minimum. Padded columns therefore give the same partition comparison.
-/

noncomputable section
namespace BMSZ.AC.Rows
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment

variable {xs ys : DualPart} {o : Bool} {n : ℕ}

def area (xs : DualPart) (k : ℕ) := ∑ i ∈ Finset.range k, width xs i

theorem area_cons (x : ℕ) (xs : DualPart) (k : ℕ) :
    area (x::xs) k = min k x + area xs k := by
  induction k with
  | zero => simp [area]
  | succ k ih =>
    unfold area at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,width_cons]
    split <;> omega

theorem area_le (xs : DualPart) (k j : ℕ) : area xs k ≤ k*j + ranks xs j := by
  induction xs generalizing j with
  | nil => simp [area,width]
  | cons x xs ih =>
    rw [area_cons]
    cases j with
    | zero =>
      have h := ih 0
      simp only [mul_zero,zero_add,ranks_zero,List.sum_cons] at h ⊢
      omega
    | succ j =>
      rw [ranks_cons,Nat.mul_succ]
      have := ih j
      omega

theorem area_eq (h : xs.SortedGE) (k : ℕ) :
    area xs k = k * width xs k + ranks xs (width xs k) := by
  induction xs with
  | nil => simp [area,width]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := sorted_cons.mp h
    rw [area_cons,ih hs,width_cons]
    split
    · rw [ranks_cons,Nat.mul_succ]
      omega
    · have h0 : width xs k = 0 := by
        have he : 0 < width xs k ↔ k < first xs := width_iff hs k 0
        omega
      rw [h0,zero_add,ranks_zero,ranks_zero,List.sum_cons]
      omega

def partition (h : xs.SortedGE) (e : xs.sum = n) : Nat.Partition n :=
  (diagram xs h).toPartition ((card_diagram h).trans e)

theorem admissible (h : Partition o xs) (e : xs.sum = n) :
    allowed o (partition h.sorted e) := by
  intro m hm
  by_cases hz : m = 0
  · subst m
    have hp := (partition h.sorted e).parts_pos (i := 0)
    rw [Multiset.count_eq_zero.mpr (fun h ↦ (lt_irrefl 0) (hp h))]
    exact Even.zero
  have he : m = 2 * ((m-1)/2) + o.toNat + 1 := by
    cases o <;> simp [single,Nat.odd_iff,Nat.even_iff] at hm ⊢ <;> omega
  rw [he]
  simpa only [partition,YoungDiagram.toPartition,Multiset.coe_count] using h.nilpotent ((m-1)/2)

theorem prefix_eq (h : xs.SortedGE) (e : xs.sum = n) (k : ℕ) :
    rowSum (partition h e) k = area xs k := by
  simp only [rowSum,row,partition,YoungDiagram.ofPartition_toPartition,row_diagram,area]

theorem prefix_le (g : ys.SortedGE) (h : xs.SortedGE) (f : ys.sum = n) (e : xs.sum = n)
    (hr : ∀ j, ranks ys j ≤ ranks xs j) (k : ℕ) :
    rowSum (partition g f) k ≤ rowSum (partition h e) k := by
  rw [prefix_eq,prefix_eq,area_eq h]
  exact (area_le ys k (width xs k)).trans (Nat.add_le_add_left (hr _) _)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {P : ClassicalSpace V} {x : Module.End ℂ V}

/-- Recover the full stratum of a row partition. -/
def stratum (P : ClassicalSpace V) (p : Nat.Partition n) :=
  shape P (YoungDiagram.ofPartition p).colLens

omit [FiniteDimensional ℂ V] in
theorem stratum_eq (P : ClassicalSpace V) (h : xs.SortedGE) (e : xs.sum = n) :
    stratum P (partition h e) = shape P xs := by
  rw [stratum,partition,YoungDiagram.ofPartition_toPartition]
  have hc (j) : (diagram xs h).colLens.getD j 0 = xs.getD j 0 :=
    ((diagram xs h).colLens_getD j).trans (column_diagram h j)
  have hs := (diagram xs h).sum_colLens_eq_card.trans (card_diagram h)
  have hr : ∀ j, ((diagram xs h).colLens.drop j).sum = (xs.drop j).sum := by
    intro j
    exact le_antisymm ((dominates_iff_ranks hs.symm).mp
      (dominates_of_columns fun i ↦ (hc i).symm) j)
      ((dominates_iff_ranks hs).mp (dominates_of_columns hc) j)
  ext y
  simp only [shape,Set.mem_ofPred_eq,HasColumns,hr]

/-- Geometric part of the covering argument. Only one specified change of
rows remains at a time. Both special orthogonal orbits are kept together. -/
def Degenerations (P : ClassicalSpace V) (o : Bool) : Prop :=
  P.ε = (if o then 1 else -1) →
  ∀ p q : Nat.Partition (finrank ℂ V), step o p q →
    stratum P p ⊆ @closure _ (Zariski.topology (Module.End ℂ V)) (stratum P q)

omit [FiniteDimensional ℂ V] in
theorem chain_closure {p q : Nat.Partition (finrank ℂ V)}
    (h : Degenerations P o) (he : P.ε = if o then 1 else -1)
    (r : Relation.ReflTransGen (step o) p q) :
    stratum P p ⊆ @closure _ (Zariski.topology (Module.End ℂ V)) (stratum P q) := by
  let := Zariski.topology (Module.End ℂ V)
  induction r with
  | refl => exact subset_closure
  | tail _ e ih => exact ih.trans (closure_minimal (h he _ _ e) isClosed_closure)

theorem of_steps (hr : Generation o (finrank ℂ V)) (hd : Degenerations P o)
    (he : P.ε = if o then 1 else -1) : ClosureOrder P xs := by
  rintro ⟨y,hy⟩ x ⟨hx,hb⟩
  have hh := hy.2.partition hy.1 he
  have hn : x ^ xs.length = 0 := by
    have hz := hb xs.length
    simp only [powerRank,List.drop_length,List.sum_nil,Nat.le_zero] at hz
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  have hc := nilpotent_columns hn
  have hg := hc.partition hx he
  have hs : o = false → Even (finrank ℂ V) := by
    rintro rfl
    rw [← hy.2.size,Nat.even_iff]
    exact pair_sum_even hh.parity
  have r := hr hs _ _ (admissible hg hc.size) (admissible hh hy.2.size)
    (prefix_le _ _ _ _ fun j ↦ (hc j).symm.le.trans (hb j))
  have h := chain_closure hd he r
  rw [stratum_eq,stratum_eq] at h
  exact h ⟨hx,hc⟩

end BMSZ.AC.Rows
