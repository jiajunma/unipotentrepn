import CombUnipotent.CountingProof.LegacyPacked

/-!
# Reading signature and epsilon from the original finite column tuples

The historical routines read the two sides consecutively and inspect the first
word on each side with the empty word as default. Neither computation requires
a reconstruction of the Young diagrams.
-/

namespace BMSZ.Counting.LegacyTwist

open LegacyFill

/-- Count all copies of a letter, including both copies of each common dot. -/
def countSymbol (d : List Word × List Word) (x : DRCSymbol) : ℕ :=
  ((d.1 ++ d.2).map fun w ↦ w.count x).sum

/-- The two exterior B labels are supplied independently of the column words. -/
def signature (d : List Word × List Word) (γ : RootType) : ℕ × ℕ :=
  let z := countSymbol d .dot
  let r := countSymbol d .r
  let s := countSymbol d .s
  let c := countSymbol d .c
  let a := countSymbol d .d
  match γ with
  | .Bplus | .Bminus | .D =>
    (z + 2 * r + c + a + (if γ = .Bplus then 1 else 0),
     z + 2 * s + c + a + (if γ = .Bminus then 1 else 0))
  | .C | .M =>
    let n := z + r + s + c + a
    (n,n)

/-- The getz default for a missing first word is the empty word. -/
def firstD (s : List Word) : Bool := decide (DRCSymbol.d ∈ s.getD 0 [])

def epsilon (d : List Word × List Word) : Fin 2 :=
  if firstD d.1 || firstD d.2 then 0 else 1

open Finset in
private theorem range_count (f : ℕ → DRCSymbol) (x : DRCSymbol) (n : ℕ) :
    ((List.range n).map f).count x = ((range n).filter fun i ↦ f i = x).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, range_add_one, filter_insert]
    by_cases hx : f n = x <;> simp [hx]

open Finset in
private theorem range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
    simp

open Finset in
theorem tuple_count (D : PaintedYoungDiagram) (x : DRCSymbol) :
    ((tuple D).map fun w ↦ w.count x).sum = D.countSym x := by
  rw [tuple, List.map_map, range_sum, PaintedYoungDiagram.countSym,
    card_eq_sum_card_fiberwise (t := range (D.shape.rowLen 0)) (f := Prod.snd)
      (fun _ h ↦ mem_range.mpr (LayerCuts.width_bound (mem_filter.mp h).1 le_rfl))]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, column, range_count]
  refine card_bij (fun i _ ↦ (i,j)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (mem_range.mp hi)), hx⟩, rfl⟩
  · intro i _ k _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨i,k⟩ h
    obtain ⟨hc,hk⟩ := mem_filter.mp h
    change k = j at hk
    subst k
    obtain ⟨hi,hx⟩ := mem_filter.mp hc
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      ((YoungDiagram.mem_cells _).mp hi)), hx⟩, rfl⟩

theorem countSymbol_packed (t : PBP) (x : DRCSymbol) :
    countSymbol (packed t) x = t.P.countSym x + t.Q.countSym x := by
  simp only [countSymbol, packed_tuple, List.map_append, List.sum_append, tuple_count]

theorem signature_packed (t : PBP) : signature (packed t) t.γ = t.signature := by
  simp only [signature, countSymbol_packed, PBP.signature]
  cases t.γ <;> rfl

theorem firstD_tuple (D : PaintedYoungDiagram) : firstD (tuple D) = D.hasDInCol0 := by
  apply Bool.eq_iff_iff.mpr
  simp only [firstD, tuple_column, column, PaintedYoungDiagram.hasDInCol0, decide_eq_true_eq,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,hd⟩
    exact ⟨(i,0), Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr hi), rfl, hd⟩⟩
  · rintro ⟨⟨i,j⟩,h⟩
    obtain ⟨hi,hj,hd⟩ := Finset.mem_filter.mp h
    change j = 0 at hj
    subst j
    exact ⟨i, YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hi), hd⟩

theorem epsilon_packed (t : PBP) : epsilon (packed t) = t.epsilon := by
  simp only [epsilon, packed_tuple, firstD_tuple, PBP.epsilon]

end BMSZ.Counting.LegacyTwist
