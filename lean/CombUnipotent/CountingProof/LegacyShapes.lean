import CombUnipotent.CountingProof.WeylShapes
import CombUnipotent.MYD.LegacyAC

/-!
# Integer padding and the ordered Weyl keys of the two Python shape loops

The regularized input is a list of positive row lengths. B and D consume
one initial row, including for empty input, before taking successive pairs.
The integer sentinel in C and D is kept until after floor division.
-/

namespace BMSZ.Counting.LegacyShapes

open DualPart Construction.LegacyAC

variable {dp : DualPart} {γ : RootType} {i : ℕ} {u v : PPSet}

def offset (γ : RootType) : ℕ := γ.pairStart 0 - 1

def sentinel (γ : RootType) : ℤ := if oddRows γ then -1 else 0

def padded (dp : DualPart) (γ : RootType) : List ℤ :=
  let xs := regular dp
  xs.map Int.ofNat ++ if xs.length % 2 ≠ offset γ then [sentinel γ] else []

theorem pair_count (dp : DualPart) (γ : RootType) :
    pairs dp γ = (regular dp).length / 2 +
      (if offset γ = 0 ∧ (regular dp).length % 2 = 1 then 1 else 0) := by
  cases γ <;> simp [pairs, offset, RootType.pairStart] <;> split <;> omega

theorem padded_length (dp : DualPart) (γ : RootType) :
    (padded dp γ).length = offset γ + 2 * pairs dp γ := by
  simp only [padded, List.length_append, List.length_map]
  split <;> cases γ <;> simp [pairs, offset, RootType.pairStart] at * <;> omega

theorem prefix_in_bounds (h : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) (dp : DualPart) :
    0 < (padded dp γ).length := by
  rw [padded_length]
  rcases h with rfl|rfl|rfl <;> simp [offset, RootType.pairStart]

theorem pair_in_bounds (hi : i < pairs dp γ) :
    offset γ + 2*i < (regular dp).length ∧
    offset γ + 2*i+1 < (padded dp γ).length := by
  rw [padded_length]
  cases γ <;> simp [offset, RootType.pairStart, pairs] at hi ⊢ <;> omega

theorem padded_get (dp : DualPart) (γ : RootType) (j : ℕ) :
    (padded dp γ).getD j (sentinel γ) =
    if j < (regular dp).length then (↑(row dp (j+1)) : ℤ) else sentinel γ := by
  simp only [padded, List.getD_eq_getElem?_getD]
  by_cases hj : j < (regular dp).length
  · rw [List.getElem?_append_left (by simpa using hj), ite_eq_left hj]
    simp [List.getElem?_eq_getElem hj, row, List.getD]
  · rw [List.getElem?_append_right (by simpa using le_of_not_gt hj), ite_eq_right hj]
    split
    · cases j - ((regular dp).map Int.ofNat).length <;> simp
    · simp

def entries (dp : DualPart) (γ : RootType) (i : ℕ) : ℤ × ℤ :=
  let rs := padded dp γ
  let j := offset γ + 2*i
  (rs.getD j (sentinel γ), rs.getD (j+1) (sentinel γ))

theorem entries_eq (hi : i < pairs dp γ) :
    entries dp γ i = (↑(row dp (γ.pairStart i)), second dp γ i) := by
  have hj : offset γ + 2*i + 1 = γ.pairStart i := by
    cases γ <;> simp [offset, RootType.pairStart] <;> omega
  simp only [entries, padded_get, ite_eq_left (pair_in_bounds hi).1, hj]
  rfl

def ppidx (dp : DualPart) (γ : RootType) : List ℕ :=
  (List.range (pairs dp γ)).filter fun i ↦
    decide ((entries dp γ i).1 > (entries dp γ i).2 ∧ 0 ≤ (entries dp γ i).2)

theorem ppidx_nodup (dp : DualPart) (γ : RootType) : (ppidx dp γ).Nodup :=
  List.nodup_range.filter _

theorem ppidx_eq (h : GoodParity dp γ) : (ppidx dp γ).toFinset = primitivePairs dp γ := by
  rw [← indices_eq h]
  ext i
  simp only [ppidx, indices, List.mem_toFinset, List.mem_filter, List.mem_range,
    Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  by_cases hi : i < pairs dp γ
  · rw [entries_eq hi]
  · simp [hi]

/-- Both integer branches, before deleting nonpositive entries. -/
def halves (odd selected : Bool) (x y : ℤ) : ℤ × ℤ :=
  if odd then
    if selected then ((x+1)/2, (y-1)/2) else ((y+1)/2, (x-1)/2)
  else if selected then (y/2, x/2) else (x/2, y/2)

def loop (dp : DualPart) (γ : RootType) (w : PPSet) : List (ℤ × ℤ) :=
  (List.range (pairs dp γ)).map fun i ↦
    halves (oddRows γ) (decide (i ∈ w)) (entries dp γ i).1 (entries dp γ i).2

def natPair (p : ℤ × ℤ) : ℕ × ℕ := (p.1.toNat, p.2.toNat)

theorem halves_eq (hi : i < pairs dp γ) (s : Bool) :
    natPair (halves (oddRows γ) s (entries dp γ i).1 (entries dp γ i).2) =
      pairHeights (oddRows γ) s (row dp (γ.pairStart i)) (row dp (γ.pairStart i+1)) := by
  rw [entries_eq hi]
  have hz : ¬γ.pairStart i < (regular dp).length → row dp (γ.pairStart i+1) = 0 := by
    intro hn
    simp [row, List.getD, List.getElem?_eq_none (le_of_not_gt hn)]
  simp only [natPair, halves, second, pairHeights]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem paired_length (odd : Bool) (xs : DualPart) (w : PPSet) :
    (paired odd xs w).length = (xs.length + 1)/2 := by
  match xs with
  | [] | [_] => simp [paired]
  | _ :: _ :: xs =>
    rw [paired, List.length_cons, paired_length]
    simp only [List.length_cons]
    omega

theorem loop_eq (dp : DualPart) (γ : RootType) (w : PPSet) :
    (loop dp γ w).map natPair =
      paired (oddRows γ) ((regular dp).drop (offset γ)) w := by
  refine List.ext_getElem ?_ ?_
  · simp only [loop, List.length_map, List.length_range, paired_length, List.length_drop]
    cases γ <;> simp [pairs, offset, RootType.pairStart] <;> omega
  intro k hk hk'
  have h : k < pairs dp γ := by simpa [loop] using hk
  simp only [loop, List.getElem_map, List.getElem_map, List.getElem_range, halves_eq h]
  have he := paired_getD (oddRows γ) ((regular dp).drop (offset γ)) w k
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at he
  cases γ <;> simpa [offset, RootType.pairStart, row, List.getD, Nat.add_comm 1,
    Nat.add_assoc] using he.symm

/-- The two integer lists, including a possible single unmatched initial row. -/
def raw (dp : DualPart) (γ : RootType) (w : PPSet) : List ℤ × List ℤ :=
  let l := (loop dp γ w).map Prod.fst
  let r := (loop dp γ w).map Prod.snd
  let x := (padded dp γ).getD 0 (sentinel γ)
  match γ with
  | .Bplus | .Bminus => (l, x/2 :: r)
  | .D => ((x+1)/2 :: l, r)
  | .C | .M => (l, r)

theorem first_eq (dp : DualPart) (γ : RootType) :
    let x := (padded dp γ).getD 0 (sentinel γ)
    let r := (regular dp).headD 0
    (x/2).toNat = r/2 ∧ ((x+1)/2).toNat = (r+1)/2 := by
  rw [padded_get]
  unfold row
  cases regular dp with
  | nil => cases γ <;> decide
  | cons a xs =>
    simp [List.getD, List.headD]
    omega

theorem raw_eq (dp : DualPart) (γ : RootType) (w : PPSet) :
    ((raw dp γ w).1.map Int.toNat, (raw dp γ w).2.map Int.toNat) =
      rawColumns (regular dp) γ w := by
  have hh := loop_eq dp γ w
  unfold offset at hh
  simp only [rawColumns, ← hh]
  have hx := first_eq dp γ
  dsimp only at hx
  cases γ <;> simp only [raw, List.map_cons, List.map_map, hx.1, hx.2] <;> rfl

/-- The positive integer filter of reg_part, followed by decreasing order.
Positive integers are recorded as natural numbers. -/
def reg (xs : List ℤ) : DualPart :=
  ((xs.filter (0 < ·)).map Int.toNat).mergeSort (· ≥ ·)

theorem reg_eq (xs : List ℤ) : reg xs = regular (xs.map Int.toNat) := by
  unfold reg regular
  congr 1
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : 0 < a
    · simp [h, show 0 < a.toNat by omega, ih]
    · simp [h, show ¬0 < a.toNat by omega, ih]

def key (dp : DualPart) (γ : RootType) (w : PPSet) : DualPart × DualPart :=
  (reg (raw dp γ w).1, reg (raw dp γ w).2)

theorem key_eq (dp : DualPart) (γ : RootType) (w : PPSet) :
    key dp γ w = columnLists dp γ w := by
  simp only [key, reg_eq, columnLists, ← raw_eq]

theorem key_colLens (dp : DualPart) (γ : RootType) (w : PPSet) :
    key dp γ w = ((shapes dp γ w).1.colLens, (shapes dp γ w).2.colLens) := by
  rw [key_eq, shapes_colLens]

theorem left_injective (hu : u ∈ selections dp γ) (hv : v ∈ selections dp γ)
    (he : (key dp γ u).1 = (key dp γ v).1) : u = v := by
  apply Weyl.detects hu hv
  simp only [key_colLens] at he
  have hl := (YoungDiagram.ofColLens?_eq_some_iff _ (shapes dp γ u).1).mpr he
  have hr := (YoungDiagram.ofColLens?_eq_some_iff _ (shapes dp γ v).1).mpr rfl
  exact Option.some.inj (hl.symm.trans hr)

theorem key_eq_iff (hu : u ∈ selections dp γ) (hv : v ∈ selections dp γ) :
    key dp γ u = key dp γ v ↔ u = v :=
  ⟨fun he ↦ left_injective hu hv (congrArg Prod.fst he), congrArg _⟩

theorem empty_key (γ : RootType) (w : PPSet) : key [] γ w = ([], []) := by
  rw [key_eq]
  cases γ <;> simp [columnLists, regular, rawColumns, paired]

end BMSZ.Counting.LegacyShapes
