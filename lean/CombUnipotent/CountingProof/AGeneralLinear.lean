import CombUnipotent.CountingProof.AReal

/-! # Both general linear factors in Counting (7.8), (7.9) and Proposition 7.4 -/

namespace BMSZ.TypeA
open Orbit

variable {μ : YoungDiagram} {xs : DualPart} {n : ℕ}

/-- GL(H) uses the same conditions and permits only dots. -/
abbrev AH (μ : YoungDiagram) := {a : AR μ // ∀ i j, a.val.paint i j = .dot}

instance (μ : YoungDiagram) : Subsingleton (AH μ) where
  allEq a b := by
    apply Subtype.ext
    apply Subtype.ext
    apply PaintedYoungDiagram.ext' (a.val.property.1.trans b.val.property.1.symm)
    funext i j
    rw [a.property,b.property]

def allDots (μ : YoungDiagram) : PaintedYoungDiagram := ⟨μ,fun _ _ ↦ .dot,fun _ _ _ ↦ rfl⟩

theorem allDots_height {D : PaintedYoungDiagram} (h : D.layerMonotone)
    (hd : ∀ i j, D.paint i j = .dot) (j : ℕ) : colCount D .dot j = D.shape.colLen j := by
  rw [dot_height h]
  apply eq_of_forall_lt_iff
  intro i
  rw [LayerCuts.Cuts.read_z,hd,YoungDiagram.mem_iff_lt_colLen]
  simp

theorem quaternionic_iff (μ : YoungDiagram) :
    Nonempty (AH μ) ↔ ∀ j, μ.colLen j % 2 = 0 := by
  constructor
  · rintro ⟨a⟩ j
    have he := a.val.property.2.even j
    rw [allDots_height a.val.property.2.mono a.property,a.val.property.1] at he
    exact he
  · intro he
    have hm : (allDots μ).layerMonotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    refine ⟨⟨⟨allDots μ,rfl,hm,fun _ _ ↦ Or.inl rfl,?_,?_,?_⟩,fun _ _ ↦ rfl⟩⟩
    · intro _ _ _ h; contradiction
    · intro _ _ _ h; contradiction
    · intro j
      rw [allDots_height hm (fun _ _ ↦ rfl)]
      exact he j

theorem card_quaternionic (μ : YoungDiagram) [Decidable (∀ j, μ.colLen j % 2 = 0)] :
    Nat.card (AH μ) = if ∀ j, μ.colLen j % 2 = 0 then 1 else 0 := by
  split
  · next h => exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,(quaternionic_iff μ).mpr h⟩
  · next h =>
    have : IsEmpty (AH μ) := not_nonempty_iff.mp (mt (quaternionic_iff μ).mp h)
    simp

theorem width_count (xs : DualPart) (i : ℕ) :
    width xs i = width xs (i+1) + xs.count (i+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [width_cons,width_cons,List.count_cons,ih]
    simp only [beq_iff_eq]
    split_ifs <;> omega

theorem mult_diagram (hs : xs.SortedGE) (i : ℕ) :
    multiplicity (diagram xs hs) i = xs.count (i+1) := by
  rw [multiplicity,row_diagram,row_diagram,width_count]
  omega

theorem even_rows (hs : xs.SortedGE) :
    (∀ j, (diagram xs hs).colLen j % 2 = 0) ↔ ∀ x ∈ xs, x % 2 = 0 := by
  simp only [column_diagram,List.getD_eq_getElem?_getD]
  constructor
  · intro he x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    simpa [List.getElem?_eq_getElem hj] using he j
  · intro he j
    by_cases hj : j < xs.length
    · simpa [List.getElem?_eq_getElem hj] using he xs[j] (List.getElem_mem hj)
    simp [List.getElem?_eq_none (le_of_not_gt hj)]

/-- Equation (7.8), with any finite cutoff above the largest row length. -/
theorem eq_7_8 (hs : xs.SortedGE) (hn : first xs ≤ n) :
    Nat.card (AR (diagram xs hs)) = ∏ i ∈ Finset.range n, (xs.count (i+1) + 1) := by
  rw [card_real]
  simp only [mult_diagram]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ xs.count (i+1) + 1)]
  have h₀ : (diagram xs hs).colLen 0 = first xs := column_diagram hs 0
  apply Finset.prod_subset (Finset.range_mono (h₀.le.trans hn))
  intro i _ hi
  have hx : (diagram xs hs).colLen 0 ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
  rw [← mult_diagram hs,multiplicity,row_zero hx]
  simp

/-- Equation (7.9) on the untransposed input rows. -/
theorem eq_7_9 (hs : xs.SortedGE) :
    Nat.card (AH (diagram xs hs)) = if ∀ x ∈ xs, x % 2 = 0 then 1 else 0 := by
  classical
  rw [card_quaternionic]
  simp only [even_rows hs]

def other (xs : DualPart) (p : ℕ) := xs.filter fun x ↦ !(x%2 == p)

theorem other_sorted (hs : xs.SortedGE) (p : ℕ) : (other xs p).SortedGE :=
  (hs.pairwise.filter _).sortedGE

theorem first_filter_le (hs : xs.SortedGE) (f : ℕ → Bool) :
    first (xs.filter f) ≤ first xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := sorted_cons.mp hs
    rw [List.filter_cons,first_cons]
    split
    · exact le_rfl
    · exact (ih hb).trans ha

theorem prop_7_4_real (hs : xs.SortedGE) (p : ℕ) :
    Nat.card (AR (diagram xs hs)) =
      Nat.card (AR (diagram (parityRows xs p) (parityRows_sorted hs p))) *
      Nat.card (AR (diagram (other xs p) (other_sorted hs p))) := by
  rw [eq_7_8 hs le_rfl,eq_7_8 (parityRows_sorted hs p) (first_filter_le hs _),
    eq_7_8 (other_sorted hs p) (first_filter_le hs _),← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold parityRows other
  by_cases he : (i+1)%2 = p
  · rw [List.count_filter (by simp [he])]
    have hn : (i+1) ∉ xs.filter (fun x ↦ !(x%2 == p)) := by simp [he]
    rw [List.count_eq_zero.mpr hn]
    simp
  · have hn : (i+1) ∉ xs.filter (fun x ↦ x%2 == p) := by simp [he]
    rw [List.count_eq_zero.mpr hn,List.count_filter (by simp [he])]
    simp

theorem prop_7_4_quaternionic (hs : xs.SortedGE) (p : ℕ) :
    Nat.card (AH (diagram xs hs)) =
      Nat.card (AH (diagram (parityRows xs p) (parityRows_sorted hs p))) *
      Nat.card (AH (diagram (other xs p) (other_sorted hs p))) := by
  rw [eq_7_9,eq_7_9,eq_7_9]
  have he : (∀ x ∈ xs, x % 2 = 0) ↔
      (∀ x ∈ parityRows xs p, x % 2 = 0) ∧ (∀ x ∈ other xs p, x % 2 = 0) := by
    simp only [parityRows,other,List.mem_filter,beq_iff_eq]
    grind
  split_ifs <;> simp_all

end BMSZ.TypeA
