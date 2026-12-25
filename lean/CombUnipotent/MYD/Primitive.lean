import CombUnipotent.MYD.PaintedChain
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sort

/-!
# Primitive pairs and the Weyl group shapes

[BMSZb, Definition 2.21 and (8.9)]. Inputs are ordinary lists of row lengths.
We normalize the partition, then use one-based row numbers and the
zero-based pair indices of `PPSet`. The labels B⁺ and B⁻ use the same shapes.
-/

namespace YoungDiagram

/-- Accept precisely the lists that occur as the column lengths of a diagram. -/
def ofColLens? (w : List ℕ) : Option YoungDiagram :=
  if h : w.Pairwise (· ≥ ·) ∧ ∀ x ∈ w, 0 < x then
    some (ofColLens w h.1.sortedGE)
  else none

theorem ofColLens?_eq_some_iff (w : List ℕ) (μ : YoungDiagram) :
    ofColLens? w = some μ ↔ μ.colLens = w := by
  constructor
  · unfold ofColLens?
    split
    · rename_i h
      intro he
      cases Option.some.inj he
      exact colLens_ofColLens h.2
    · simp
  · rintro rfl
    have h : μ.colLens.Pairwise (· ≥ ·) ∧ ∀ x ∈ μ.colLens, 0 < x :=
      ⟨μ.colLens_sorted.pairwise, μ.pos_of_mem_colLens⟩
    rw [ofColLens?, dif_pos h, ofColLens_colLens]

end YoungDiagram

namespace DualPart

/-- Sort in decreasing order and remove zeros, preserving multiplicities. -/
def regular (dp : DualPart) : DualPart :=
  (dp.filter (0 < ·)).mergeSort (· ≥ ·)

theorem regular_sorted (dp : DualPart) : (regular dp).SortedGE :=
  List.sortedGE_mergeSort

theorem regular_pos (dp : DualPart) : ∀ x ∈ regular dp, 0 < x := by
  intro x hx
  have h : x ∈ dp.filter (0 < ·) := (List.mergeSort_perm _ _).mem_iff.mp hx
  simpa using (List.mem_filter.mp h).2

theorem regular_eq {dp : DualPart} (hs : dp.SortedGE) (hp : ∀ x ∈ dp, 0 < x) :
    regular dp = dp := by
  unfold regular
  rw [List.filter_eq_self.mpr (by simpa using hp)]
  exact List.mergeSort_eq_self _ hs.pairwise

@[simp] theorem regular_regular (dp : DualPart) : regular (regular dp) = regular dp :=
  regular_eq (regular_sorted dp) (regular_pos dp)

@[simp] theorem regular_colLens (μ : YoungDiagram) : regular μ.colLens = μ.colLens :=
  regular_eq μ.colLens_sorted μ.pos_of_mem_colLens

/-- The descending partition after deleting the first row. -/
theorem regular_tail (dp : DualPart) : regular (regular dp).tail = (regular dp).tail :=
  regular_eq ((regular_sorted dp).pairwise.tail.sortedGE)
    (fun x hx ↦ regular_pos dp x (List.mem_of_mem_tail hx))

/-- One-based rows, with zero extension. The convention at index zero is immaterial. -/
def row (dp : DualPart) (i : ℕ) : ℕ := (regular dp).getD (i - 1) 0

theorem row_tail (dp : DualPart) {i : ℕ} (hi : 0 < i) :
    row (regular dp).tail i = row dp (i + 1) := by
  unfold row
  rw [regular_tail]
  cases i with
  | zero => omega
  | succ i => cases regular dp <;> simp [List.getD]

/-- Indices of primitive pairs. The finite search bound is redundant in the specification. -/
def primitivePairs (dp : DualPart) (γ : RootType) : PPSet :=
  (Finset.range (regular dp).length).filter fun k ↦
    let i := γ.pairStart k
    row dp (i + 1) < row dp i ∧ (row dp i - row dp (i + 1)) % 2 = 0

theorem mem_primitivePairs (dp : DualPart) (γ : RootType) (k : ℕ) :
    k ∈ primitivePairs dp γ ↔
      row dp (γ.pairStart k + 1) < row dp (γ.pairStart k) ∧
      (row dp (γ.pairStart k) - row dp (γ.pairStart k + 1)) % 2 = 0 := by
  rw [primitivePairs, Finset.mem_filter, Finset.mem_range]
  refine and_iff_right_of_imp ?_
  intro h
  by_contra! hn
  have he : (regular dp).length ≤ γ.pairStart k - 1 := by
    cases γ <;> simp [RootType.pairStart] <;> omega
  have hz : row dp (γ.pairStart k) = 0 := by
    simp [row, List.getD, List.getElem?_eq_none he]
  exact Nat.not_lt_zero _ (hz ▸ h.1)

/-- All choices of the primitive-pair subset ℘. -/
def selections (dp : DualPart) (γ : RootType) : Finset PPSet :=
  (primitivePairs dp γ).powerset

theorem mem_selections (dp : DualPart) (γ : RootType) (wp : PPSet) :
    wp ∈ selections dp γ ↔ wp.IsPrimitiveFor γ (row dp) := by
  rw [selections, Finset.mem_powerset]
  constructor
  · rintro h _ ⟨k, hk, rfl⟩
    exact (mem_primitivePairs dp γ k).mp (h hk)
  · intro h k hk
    exact (mem_primitivePairs dp γ k).mpr (h _ ⟨k, hk, rfl⟩)

theorem card_selections (dp : DualPart) (γ : RootType) :
    (selections dp γ).card = 2 ^ (primitivePairs dp γ).card :=
  Finset.card_powerset _

/-- Deleting row one carries the full primitive set onto the next primitive set,
including the case in which the first pair disappears. -/
theorem primitivePairs_descend (dp : DualPart) {γ δ : RootType} (hd : γ.IsLiftFrom δ) :
    (primitivePairs dp γ).descend γ = primitivePairs (regular dp).tail δ := by
  ext k
  have hp : 0 < δ.pairStart k := by cases δ <;> simp [RootType.pairStart]
  rw [mem_primitivePairs, row_tail dp (Nat.succ_pos _), row_tail dp hp]
  rcases hd with rfl | rfl
  · cases γ <;>
      simp [PPSet.descend, PPSet.descendBD, PPSet.mem_descendCM, mem_primitivePairs,
        RootType.dualDescent, RootType.pairStart, Nat.mul_add, Nat.add_assoc]
  · cases δ <;>
      simp [PPSet.descend, PPSet.descendBD, PPSet.mem_descendCM, mem_primitivePairs,
        RootType.dualDescent, RootType.pairStart, Nat.mul_add, Nat.add_assoc]

theorem descend_mem_selections {dp : DualPart} {wp : PPSet} {γ δ : RootType}
    (h : wp ∈ selections dp γ) (hd : γ.IsLiftFrom δ) :
    wp.descend γ ∈ selections (regular dp).tail δ := by
  rw [mem_selections] at h ⊢
  intro i hi
  rw [row_tail dp (Nat.succ_pos _), row_tail dp hi.pos]
  exact h.descend hd i hi

/-- Every selection after descent has a preimage. Take precisely the surviving
indices, without choosing a possible first pair that would be deleted. -/
theorem selections_descend (dp : DualPart) {γ δ : RootType} (hd : γ.IsLiftFrom δ) :
    (selections dp γ).image (fun wp ↦ wp.descend γ) = selections (regular dp).tail δ := by
  ext wp
  rw [Finset.mem_image]
  refine ⟨fun ⟨w, hw, he⟩ ↦ he ▸ descend_mem_selections hw hd, ?_⟩
  rw [selections, Finset.mem_powerset, ← primitivePairs_descend dp hd]
  intro h
  have cm (s : PPSet) (hs : wp ⊆ s.descendCM) :
      ∃ w ∈ s.powerset, PPSet.descendCM w = wp := by
    refine ⟨wp.image (· + 1), Finset.mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact (PPSet.mem_descendCM s k).mp (hs hk)
    · ext k
      simp [PPSet.mem_descendCM]
  unfold selections
  cases γ <;> first | exact ⟨wp, Finset.mem_powerset.mpr h, rfl⟩ | exact cm _ h

/-- C,D use the odd-row formulas, while M and the two B labels use even rows. -/
def oddRows : RootType → Bool
  | .C | .D => true
  | .Bplus | .Bminus | .M => false

/-- Good parity for the positive parts, as in [BMSZb, §2.8]. -/
def GoodParity (dp : DualPart) (γ : RootType) : Prop :=
  ∀ r ∈ dp, 0 < r → r % 2 = (oddRows γ).toNat

private theorem row_parity {dp : DualPart} {γ : RootType} (h : GoodParity dp γ)
    (i : ℕ) (hp : 0 < row dp i) : row dp i % 2 = (oddRows γ).toNat := by
  refine h _ ?_ hp
  have hm : row dp i ∈ regular dp := by
    unfold row List.getD at hp ⊢
    cases he : (regular dp)[i - 1]? with
    | none => simp [he] at hp
    | some r => exact List.mem_of_getElem? he
  have hf : row dp i ∈ dp.filter (0 < ·) := (List.mergeSort_perm _ _).mem_iff.mp hm
  exact (List.mem_filter.mp hf).1

/-- For good parity, a strict drop is primitive except for the last unpaired
odd row. Thus zero padding is allowed in B,M. The sentinel -1 in the C,D
algorithm excludes exactly the case in which the second row is absent. -/
theorem mem_primitivePairs_of_goodParity {dp : DualPart} {γ : RootType}
    (h : GoodParity dp γ) (k : ℕ) :
    k ∈ primitivePairs dp γ ↔
      row dp (γ.pairStart k + 1) < row dp (γ.pairStart k) ∧
      (oddRows γ = false ∨ 0 < row dp (γ.pairStart k + 1)) := by
  rw [mem_primitivePairs, and_congr_right_iff]
  intro hlt
  have hx := row_parity h _ (Nat.zero_lt_of_lt hlt)
  by_cases hy : 0 < row dp (γ.pairStart k + 1)
  · have := row_parity h _ hy
    omega
  · cases he : oddRows γ <;> simp [he] at hx ⊢ <;> omega

/-- The two contributions of a pair, in left-right order. Equation (8.9)
lists the right column first for C and D. -/
def pairHeights (odd swap : Bool) (x y : ℕ) : ℕ × ℕ :=
  if odd then
    if swap then ((x + 1) / 2, (y - 1) / 2) else ((y + 1) / 2, (x - 1) / 2)
  else if swap then (y / 2, x / 2) else (x / 2, y / 2)

/-- Pair the remaining rows in order. Each recursion consumes one pair index.
A missing second row is padded by zero. -/
def paired (odd : Bool) : DualPart → PPSet → List (ℕ × ℕ)
  | [], _ => []
  | [x], wp => [pairHeights odd (decide (0 ∈ wp)) x 0]
  | x :: y :: xs, wp =>
      pairHeights odd (decide (0 ∈ wp)) x y :: paired odd xs wp.descendCM

/-- Index k acts only on rows 2k and 2k+1 of the paired part (zero based).
The equation holds even beyond the end, where both heights are zero. -/
theorem paired_getD (odd : Bool) (xs : DualPart) (wp : PPSet) (k : ℕ) :
    (paired odd xs wp).getD k (0, 0) =
      pairHeights odd (decide (k ∈ wp)) (xs.getD (2 * k) 0) (xs.getD (2 * k + 1) 0) := by
  induction k generalizing xs wp with
  | zero =>
    match xs with
    | [] => cases odd <;> simp [paired, pairHeights, List.getD]
    | [_] => rfl
    | _ :: _ :: _ => rfl
  | succ k ih =>
    match xs with
    | [] | [_] =>
      cases odd <;>
        simp [paired, pairHeights, List.getD, Nat.mul_add, Nat.add_assoc]
    | _ :: _ :: xs =>
      simpa [paired, List.getD, PPSet.mem_descendCM, Nat.mul_add, Nat.add_assoc] using
        ih xs wp.descendCM

/-- The unpaired first row in B goes to Q, in D to P. In the other two
types pairing starts at the very first row. Keep zeros until this step ends. -/
def rawColumns (rows : DualPart) (γ : RootType) (wp : PPSet) : DualPart × DualPart :=
  let pairs := paired (oddRows γ) (rows.drop (γ.pairStart 0 - 1)) wp
  let left := pairs.map Prod.fst
  let right := pairs.map Prod.snd
  match γ with
  | .Bplus | .Bminus => (left, rows.headD 0 / 2 :: right)
  | .D => ((rows.headD 0 + 1) / 2 :: left, right)
  | .C | .M => (left, right)

/-- Column lengths for the Weyl group representation indexed by ℘.
Membership in selections specifies the admissible inputs. -/
def columnLists (dp : DualPart) (γ : RootType) (wp : PPSet) : DualPart × DualPart :=
  let cols := rawColumns (regular dp) γ wp
  (regular cols.1, regular cols.2)

/-- Young diagrams for (8.9). Every normalized column list is valid. -/
def shapes (dp : DualPart) (γ : RootType) (wp : PPSet) : YoungDiagram × YoungDiagram :=
  let cols := rawColumns (regular dp) γ wp
  (YoungDiagram.ofColLens (regular cols.1) (regular_sorted _),
   YoungDiagram.ofColLens (regular cols.2) (regular_sorted _))

theorem shapes_colLens (dp : DualPart) (γ : RootType) (wp : PPSet) :
    ((shapes dp γ wp).1.colLens, (shapes dp γ wp).2.colLens) = columnLists dp γ wp :=
  Prod.ext (YoungDiagram.colLens_ofColLens (regular_pos _))
    (YoungDiagram.colLens_ofColLens (regular_pos _))

/-! ## Column-by-column specification of (8.9) -/

/-- Column occupied on the left by pair k. The first column is separate in D. -/
def leftSlot (γ : RootType) (k : ℕ) : ℕ :=
  match γ with
  | .D => k + 1
  | _ => k

/-- Column occupied on the right by pair k. The first column is separate in B. -/
def rightSlot (γ : RootType) (k : ℕ) : ℕ :=
  match γ with
  | .Bplus | .Bminus => k + 1
  | _ => k

private theorem raw_pair (dp : DualPart) (γ : RootType) (wp : PPSet) (k : ℕ) :
    ((rawColumns (regular dp) γ wp).1.getD (leftSlot γ k) 0,
     (rawColumns (regular dp) γ wp).2.getD (rightSlot γ k) 0) =
    pairHeights (oddRows γ) (decide (k ∈ wp))
      (row dp (γ.pairStart k)) (row dp (γ.pairStart k + 1)) := by
  have get (xs : List (ℕ × ℕ)) :
      ((xs.map Prod.fst).getD k 0, (xs.map Prod.snd).getD k 0) = xs.getD k (0, 0) := by
    simp only [List.getD, List.getElem?_map]
    cases xs[k]? <;> rfl
  have h := (get _).trans (paired_getD (oddRows γ)
    ((regular dp).drop (γ.pairStart 0 - 1)) wp k)
  cases γ <;>
    simpa [rawColumns, RootType.pairStart, leftSlot, rightSlot, row, List.getD,
      Nat.add_comm 1, Nat.add_assoc] using h

private theorem row_le (dp : DualPart) {i j : ℕ} (h : i ≤ j) : row dp j ≤ row dp i := by
  by_cases hj : j - 1 < (regular dp).length
  · have hi : i - 1 < (regular dp).length := by omega
    simpa [row, List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using
      (regular_sorted dp).getElem_ge_getElem_of_le (hi := hj) (hj := hi) (by omega)
  · simp [row, List.getD, List.getElem?_eq_none (not_lt.mp hj)]

private theorem raw_sorted (dp : DualPart) (γ : RootType) (wp : PPSet) :
    (rawColumns (regular dp) γ wp).1.SortedGE ∧
    (rawColumns (regular dp) γ wp).2.SortedGE := by
  let l := fun j ↦ (rawColumns (regular dp) γ wp).1.getD j 0
  let r := fun j ↦ (rawColumns (regular dp) γ wp).2.getD j 0
  have dec (k : ℕ) :
      l (leftSlot γ (k + 1)) ≤ l (leftSlot γ k) ∧
      r (rightSlot γ (k + 1)) ≤ r (rightSlot γ k) := by
    change (l (leftSlot γ (k + 1)), r (rightSlot γ (k + 1))) ≤
      (l (leftSlot γ k), r (rightSlot γ k))
    unfold l r
    rw [raw_pair, raw_pair]
    have h₁ := row_le dp (show γ.pairStart k ≤ γ.pairStart k + 1 by omega)
    have h₂ := row_le dp (show γ.pairStart k + 1 ≤ γ.pairStart (k + 1) by
      cases γ <;> simp [RootType.pairStart])
    have h₃ := row_le dp (show γ.pairStart (k + 1) ≤ γ.pairStart (k + 1) + 1 by omega)
    unfold pairHeights
    split_ifs <;> simp only [Prod.mk_le_mk] <;> omega
  have first :
      l (leftSlot γ 0) ≤ (row dp 1 + 1) / 2 ∧ r (rightSlot γ 0) ≤ row dp 1 / 2 := by
    change (l (leftSlot γ 0), r (rightSlot γ 0)) ≤ ((row dp 1 + 1) / 2, row dp 1 / 2)
    unfold l r
    rw [raw_pair]
    have h₁ := row_le dp (show 1 ≤ γ.pairStart 0 by cases γ <;> simp [RootType.pairStart])
    have h₂ := row_le dp (show γ.pairStart 0 ≤ γ.pairStart 0 + 1 by omega)
    unfold pairHeights
    split_ifs <;> simp only [Prod.mk_le_mk] <;> omega
  have hL : γ = .D → l 0 = (row dp 1 + 1) / 2 := by
    rintro rfl
    simp [l, rawColumns, row, List.getD, List.headD]
    cases regular dp <;> rfl
  have hR : γ = .Bplus ∨ γ = .Bminus → r 0 = row dp 1 / 2 := by
    rintro (rfl | rfl) <;> simp [r, rawColumns, row, List.getD, List.headD] <;>
      cases regular dp <;> rfl
  have ls : Antitone l := by
    apply antitone_nat_of_succ_le
    intro j
    by_cases hd : γ = .D
    · cases j with
      | zero => rw [hL hd]; simpa [hd, leftSlot] using first.1
      | succ j => simpa [hd, leftSlot] using (dec j).1
    · cases γ <;> first | exact (dec j).1 | contradiction
  have rs : Antitone r := by
    apply antitone_nat_of_succ_le
    intro j
    by_cases hb : γ = .Bplus ∨ γ = .Bminus
    · cases j with
      | zero => rw [hR hb]; rcases hb with rfl | rfl <;> exact first.2
      | succ j => rcases hb with rfl | rfl <;> exact (dec j).2
    · cases γ <;> first | exact (dec j).2 | simp at hb
  have sorted (xs : DualPart) (h : Antitone fun j ↦ xs.getD j 0) : xs.SortedGE := by
    intro i j hij
    simpa [List.getD, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt] using
      h (show (i : ℕ) ≤ (j : ℕ) from hij)
  exact ⟨sorted _ ls, sorted _ rs⟩

private theorem regular_getD {xs : DualPart} (h : xs.SortedGE) (j : ℕ) :
    (regular xs).getD j 0 = xs.getD j 0 := by
  unfold regular
  rw [List.mergeSort_eq_self _ (h.pairwise.sublist (List.filter_sublist))]
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | zero =>
      have hz (x : ℕ) (hx : x ∈ 0 :: xs) : x = 0 := by
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp h.pairwise).1 x hx)
      have he : (0 :: xs).filter (0 < ·) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [hz x hx]
      rw [he]
      unfold List.getD
      cases hj : (0 :: xs)[j]? with
      | none => simp
      | some x => simp [hz x (List.mem_of_getElem? hj)]
    | succ a =>
      simp only [List.filter_cons, Nat.succ_pos, decide_true, ↓reduceIte]
      cases j with
      | zero => rfl
      | succ j => exact ih h.pairwise.tail.sortedGE j

private theorem diagram_colLen (μ : YoungDiagram) (j : ℕ) :
    μ.colLen j = μ.colLens.getD j 0 := by
  by_cases hj : j < μ.colLens.length
  · simp [List.getD, List.getElem?_eq_getElem hj, YoungDiagram.getElem_colLens]
  · simp only [List.getD, List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]
    rw [YoungDiagram.length_colLens] at hj
    by_contra h
    exact hj (YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h)))

private theorem shapes_raw (dp : DualPart) (γ : RootType) (wp : PPSet) (j i : ℕ) :
    ((shapes dp γ wp).1.colLen j, (shapes dp γ wp).2.colLen i) =
    ((rawColumns (regular dp) γ wp).1.getD j 0,
     (rawColumns (regular dp) γ wp).2.getD i 0) := by
  rw [diagram_colLen, diagram_colLen]
  simp only [shapes, YoungDiagram.colLens_ofColLens (regular_pos _)]
  exact Prod.ext (regular_getD (raw_sorted dp γ wp).1 j)
    (regular_getD (raw_sorted dp γ wp).2 i)

/-- The actual column lengths of both diagrams obey (8.9) for every pair index.
This includes the terminal zero or tailed pair. -/
theorem shapes_pair (dp : DualPart) (γ : RootType) (wp : PPSet) (k : ℕ) :
    ((shapes dp γ wp).1.colLen (leftSlot γ k), (shapes dp γ wp).2.colLen (rightSlot γ k)) =
    pairHeights (oddRows γ) (decide (k ∈ wp))
      (row dp (γ.pairStart k)) (row dp (γ.pairStart k + 1)) :=
  (shapes_raw dp γ wp _ _).trans (raw_pair dp γ wp k)

theorem shapes_first_B (dp : DualPart) {γ : RootType} (hb : γ = .Bplus ∨ γ = .Bminus)
    (wp : PPSet) : (shapes dp γ wp).2.colLen 0 = row dp 1 / 2 := by
  have h := shapes_raw dp γ wp 0 0
  simp only [Prod.mk.injEq] at h
  rw [h.2]
  rcases hb with rfl | rfl <;> unfold row <;> cases regular dp <;> rfl

theorem shapes_first_D (dp : DualPart) (wp : PPSet) :
    (shapes dp .D wp).1.colLen 0 = (row dp 1 + 1) / 2 := by
  have h := shapes_raw dp .D wp 0 0
  simp only [Prod.mk.injEq] at h
  rw [h.1]
  unfold row
  cases regular dp <;> rfl

/-! ## Compatibility with the fixed shapes of the counting theorems -/

/-- Special columns (2.16), using the original, unmodified counting functions. -/
def specialColumns (dp : DualPart) : RootType → DualPart × DualPart
  | .Bplus | .Bminus => (dpartColLensP_B dp, dpartColLensQ_B dp)
  | .M => (dpartColLensP_M dp, dpartColLensQ_M dp)
  | .D => (dpartColLensP_D dp, dpartColLensQ_D dp)
  | .C => (dpartColLensP_C dp, dpartColLensQ_C dp)

private def trim (xs : DualPart) := xs.filter (0 < ·)

private theorem trim_cons (x : ℕ) (xs : DualPart) :
    trim (x :: xs) = if 0 < x then x :: trim xs else trim xs := by
  simp [trim, List.filter_cons]

private theorem empty_shift : PPSet.descendCM ∅ = ∅ := by
  ext k
  simp [PPSet.mem_descendCM]

private theorem unpaired_B (x : ℕ) (xs : DualPart) (hx : 2 ≤ x)
    (hs : ∀ y ∈ xs, 2 ≤ y) :
    dpartColLensP_B (x :: xs) = dpartColLensQ_B xs ∧
    dpartColLensQ_B (x :: xs) = x / 2 :: dpartColLensP_B xs := by
  match xs with
  | [] => simp [dpartColLensP_B, dpartColLensQ_B, show x > 0 by omega]
  | [y] =>
    have hy := hs y (by simp)
    simp [dpartColLensP_B, dpartColLensQ_B, show y > 0 by omega]
  | y :: z :: xs =>
    obtain ⟨hi, hj⟩ := unpaired_B z xs (hs z (by simp)) (fun t ht ↦ hs t (by simp [ht]))
    simp [dpartColLensP_B, dpartColLensQ_B, hi, hj]

private theorem unpaired_D (x : ℕ) (xs : DualPart) :
    dpartColLensP_D (x :: xs) = (x + 1) / 2 :: dpartColLensP_C xs ∧
    dpartColLensQ_D (x :: xs) = dpartColLensQ_C xs := by
  match xs with
  | [] | [_] | _ :: _ :: _ => exact ⟨rfl, rfl⟩

private theorem paired_empty_M (xs : DualPart) (hs : ∀ x ∈ xs, 2 ≤ x) :
    trim ((paired false xs ∅).map Prod.fst) = dpartColLensQ_B xs ∧
    trim ((paired false xs ∅).map Prod.snd) = dpartColLensP_B xs := by
  match xs with
  | [] => exact ⟨rfl, rfl⟩
  | [x] =>
    have hx := hs x (by simp)
    simp [paired, pairHeights, trim, dpartColLensQ_B, dpartColLensP_B,
      show 0 < x / 2 by omega, show x > 0 by omega]
  | x :: y :: xs =>
    have hx := hs x (by simp)
    have hy := hs y (by simp)
    obtain ⟨hl, hr⟩ := paired_empty_M xs (fun z hz ↦ hs z (by simp [hz]))
    simp [paired, pairHeights, trim_cons, empty_shift, dpartColLensQ_B, dpartColLensP_B,
      show 0 < x / 2 by omega, show 0 < y / 2 by omega, hl, hr]

private theorem paired_empty_C (xs : DualPart) (hs : ∀ x ∈ xs, x % 2 = 1) :
    trim ((paired true xs ∅).map Prod.fst) = dpartColLensP_C xs ∧
    trim ((paired true xs ∅).map Prod.snd) = dpartColLensQ_C xs := by
  match xs with
  | [] => exact ⟨rfl, rfl⟩
  | [x] =>
    have hx := hs x (by simp)
    have he : 0 < (x - 1) / 2 ↔ x > 1 := by omega
    simp [paired, pairHeights, List.filter_cons, dpartColLensP_C, dpartColLensQ_C, he, trim]
  | x :: y :: xs =>
    have hx := hs x (by simp)
    have hy := hs y (by simp)
    have he : 0 < (x - 1) / 2 ↔ x > 1 := by omega
    obtain ⟨hl, hr⟩ := paired_empty_C xs (fun z hz ↦ hs z (by simp [hz]))
    obtain ⟨hp, hq⟩ := unpaired_D y xs
    simp [paired, pairHeights, trim_cons, empty_shift, dpartColLensP_C, dpartColLensQ_C,
      show 0 < (y + 1) / 2 by omega, hl, hr, hp, hq, he]

private theorem trim_B (dp : DualPart) (h : ∀ x ∈ dp, 2 ≤ x) :
    (trim (rawColumns dp .Bplus ∅).1, trim (rawColumns dp .Bplus ∅).2) =
      specialColumns dp .Bplus := by
  match dp with
  | [] => rfl
  | x :: xs =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 2 ≤ y := fun y hy ↦ h y (by simp [hy])
    obtain ⟨hp, hq⟩ := unpaired_B x xs hx hs
    obtain ⟨hl, hr⟩ := paired_empty_M xs hs
    simp [rawColumns, oddRows, RootType.pairStart, specialColumns, trim_cons, hp, hq,
      hl, hr, show 0 < x / 2 by omega]

private theorem trim_D (dp : DualPart) (h : ∀ x ∈ dp, x % 2 = 1) :
    (trim (rawColumns dp .D ∅).1, trim (rawColumns dp .D ∅).2) =
      specialColumns dp .D := by
  match dp with
  | [] => rfl
  | x :: xs =>
    have hx := h x (by simp)
    obtain ⟨hp, hq⟩ := unpaired_D x xs
    obtain ⟨hl, hr⟩ := paired_empty_C xs (fun y hy ↦ h y (by simp [hy]))
    simp [rawColumns, oddRows, RootType.pairStart, specialColumns, trim_cons, hp, hq,
      hl, hr, show 0 < (x + 1) / 2 by omega]

/-- The empty selection gives exactly the column lists used in the existing
fixed-shape counting theorems, without any further normalization. -/
theorem columnLists_empty (dp : DualPart) (γ : RootType)
    (hs : dp.SortedGE) (hp : ∀ x ∈ dp, 0 < x) (hg : GoodParity dp γ) :
    columnLists dp γ ∅ = specialColumns dp γ := by
  have hreg := regular_eq hs hp
  have ho := raw_sorted dp γ ∅
  rw [hreg] at ho
  have trim_eq {xs : DualPart} (h : xs.SortedGE) : regular xs = trim xs :=
    List.mergeSort_eq_self _ (h.pairwise.sublist List.filter_sublist)
  unfold columnLists
  rw [hreg]
  dsimp only
  rw [trim_eq ho.1, trim_eq ho.2]
  have he (h : oddRows γ = false) : ∀ x ∈ dp, 2 ≤ x := by
    intro x hx
    have h₁ := hp x hx
    have h₂ := hg x hx h₁
    simp [h] at h₂
    omega
  have hod (h : oddRows γ = true) : ∀ x ∈ dp, x % 2 = 1 := by
    intro x hx
    simpa [h] using hg x hx (hp x hx)
  cases γ with
  | Bplus | Bminus => exact trim_B dp (he rfl)
  | D => exact trim_D dp (hod rfl)
  | C =>
    obtain ⟨hl, hr⟩ := paired_empty_C dp (hod rfl)
    exact Prod.ext hl hr
  | M =>
    obtain ⟨hl, hr⟩ := paired_empty_M dp (he rfl)
    exact Prod.ext hl hr

/-! ## Compatibility with one step of descent -/

private theorem raw_descend (rows : DualPart) {γ δ : RootType} (hd : γ.IsLiftFrom δ)
    {wp : PPSet} (h : ¬ wp.HasPair γ 1) (j : ℕ) :
    ((rawColumns rows.tail δ (wp.descend γ)).1.getD j 0,
     (rawColumns rows.tail δ (wp.descend γ)).2.getD j 0) =
    ((rawColumns rows γ wp).1.getD (if PBP.descentSide γ = .L then j + 1 else j) 0,
     (rawColumns rows γ wp).2.getD (if PBP.descentSide γ = .R then j + 1 else j) 0) := by
  rw [PPSet.hasPair_one] at h
  have casesRows : rows = [] ∨ (∃ r, rows = [r]) ∨ ∃ r s xs, rows = r :: s :: xs := by
    match rows with
    | [] => exact .inl rfl
    | [r] => exact .inr (.inl ⟨r, rfl⟩)
    | r :: s :: xs => exact .inr (.inr ⟨r, s, xs, rfl⟩)
  rcases hd with rfl | rfl
  · cases γ <;> simp at h <;>
      rcases casesRows with rfl | ⟨r, rfl⟩ | ⟨r, s, xs, rfl⟩ <;>
      simp [rawColumns, PPSet.descend, PPSet.descendBD, RootType.dualDescent,
        RootType.pairStart, PBP.descentSide, oddRows, paired, pairHeights, h, List.getD]
    all_goals cases j <;> rfl
  · cases δ <;> simp [RootType.dualDescent] at h <;>
      rcases casesRows with rfl | ⟨r, rfl⟩ | ⟨r, s, xs, rfl⟩ <;>
      simp [rawColumns, PPSet.descend, PPSet.descendBD, RootType.dualDescent,
        RootType.pairStart, PBP.descentSide, oddRows, paired, pairHeights, h, List.getD]
    all_goals cases j <;> rfl

/-- If (1,2) is absent, remove the prescribed first column on the original
shapes. In C,M with (1,2) selected, one must first undo that selection. -/
theorem shapes_descend (dp : DualPart) {γ δ : RootType} (hd : γ.IsLiftFrom δ)
    {wp : PPSet} (h : ¬ wp.HasPair γ 1) :
    shapes (regular dp).tail δ (wp.descend γ) =
      ((if PBP.descentSide γ = .L then (shapes dp γ wp).1.shiftLeft else (shapes dp γ wp).1),
       (if PBP.descentSide γ = .R then (shapes dp γ wp).2.shiftLeft else (shapes dp γ wp).2)) := by
  have eq (j : ℕ) :
      ((shapes (regular dp).tail δ (wp.descend γ)).1.colLen j,
       (shapes (regular dp).tail δ (wp.descend γ)).2.colLen j) =
      ((shapes dp γ wp).1.colLen (if PBP.descentSide γ = .L then j + 1 else j),
       (shapes dp γ wp).2.colLen (if PBP.descentSide γ = .R then j + 1 else j)) := by
    rw [shapes_raw, shapes_raw, regular_tail]
    exact raw_descend (regular dp) hd h j
  apply Prod.ext
  · ext ⟨i, j⟩
    have he := (Prod.mk.inj (eq j)).1
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, he]
    split <;> simp [YoungDiagram.colLen_shiftLeft]
  · ext ⟨i, j⟩
    have he := (Prod.mk.inj (eq j)).2
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, he]
    split <;> simp [YoungDiagram.colLen_shiftLeft]

/-- For C or M, changing the selection of the first pair before descent
does not change the surviving indices. This is the shape step in §10.4. -/
theorem shapes_descend_erase (dp : DualPart) {γ δ : RootType} (hd : γ.IsLiftFrom δ)
    (hc : γ = .C ∨ γ = .M) (wp : PPSet) :
    shapes (regular dp).tail δ (wp.descend γ) =
      ((if PBP.descentSide γ = .L then (shapes dp γ (wp.erase 0)).1.shiftLeft
        else (shapes dp γ (wp.erase 0)).1),
       (if PBP.descentSide γ = .R then (shapes dp γ (wp.erase 0)).2.shiftLeft
        else (shapes dp γ (wp.erase 0)).2)) := by
  have h : PPSet.descend (wp.erase 0) γ = wp.descend γ := by
    ext k
    rcases hc with rfl | rfl <;> simp [PPSet.descend, PPSet.mem_descendCM]
  rw [← h]
  exact shapes_descend dp hd (by simp [PPSet.hasPair_one])

/-! ## Boundary cases -/

-- The final (2,0) is primitive in B, even with unsorted input and a zero.
example : primitivePairs [2, 0, 4] .Bminus = {0} := by
  simp only [primitivePairs, row, regular, List.mergeSort_eq_insertionSort]
  decide
example : columnLists [2, 0, 4] .Bminus {0} = ([], [2, 1]) := by
  simp only [columnLists, regular, List.mergeSort_eq_insertionSort]
  decide

-- In C the final (1,0) is tailed. Swapping (5,3) changes both columns.
example : primitivePairs [5, 3, 1] .C = {0} := by
  simp only [primitivePairs, row, regular, List.mergeSort_eq_insertionSort]
  decide
example : columnLists [5, 3, 1] .C {0} = ([3], [1]) := by
  simp only [columnLists, regular, List.mergeSort_eq_insertionSort]
  decide

-- The choices survive descent at the prescribed indices.
example : primitivePairs [6, 4, 2] .M = {0, 1} := by
  simp only [primitivePairs, row, regular, List.mergeSort_eq_insertionSort]
  decide
example : columnLists [6, 4, 2] .M {0, 1} = ([2], [3, 1]) := by
  simp only [columnLists, regular, List.mergeSort_eq_insertionSort]
  decide
example : columnLists [7, 5, 3, 1] .D {0} = ([4, 3], [1]) := by
  simp only [columnLists, regular, List.mergeSort_eq_insertionSort]
  decide

end DualPart
