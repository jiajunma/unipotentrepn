import CombUnipotent.Orbit.Descent
import CombUnipotent.Analysis.Parameters

/-!
# Complex parabolic induction of nilpotent orbits

This is the CM rule for a zero orbit on the GL factor, in the range of
[BMSZ, §9.6]. Column lists permit trailing zeros. First insert two columns of
height κ. The parity collapse is characterized by the dominance order on all
classical partitions of the new size, independently of the three-column rule.
-/

namespace BMSZ.Orbit
open BMSZ.Analysis (Kind)
open DualPart (PairParity)

variable {xs ys : DualPart} {a b c k : ℕ} {o : Bool}

def first (xs : DualPart) := xs.getD 0 0
def second (xs : DualPart) := xs.getD 1 0

@[simp] theorem first_cons (x : ℕ) (xs : DualPart) : first (x :: xs) = x := rfl
@[simp] theorem second_cons (x : ℕ) (xs : DualPart) : second (x :: xs) = first xs := rfl
@[simp] theorem first_nil : first [] = 0 := rfl
@[simp] theorem second_nil : second [] = 0 := rfl

theorem sum_split (xs : DualPart) : xs.sum = first xs + xs.tail.sum := by
  cases xs <;> simp

theorem first_tail (xs : DualPart) : first xs.tail = second xs := by
  cases xs <;> rfl

theorem sorted_cons {a : ℕ} {xs : DualPart} :
    (a :: xs).SortedGE ↔ first xs ≤ a ∧ xs.SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_cons, List.sortedGE_iff_pairwise]
  cases xs with
  | nil => simp
  | cons x xs =>
    simp only [first_cons, List.forall_mem_cons, List.pairwise_cons]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦
      ⟨⟨h.1, fun y hy ↦ (h.2.1 y hy).trans h.1⟩, h.2⟩⟩

theorem second_le_first (hs : xs.SortedGE) : second xs ≤ first xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs => exact (sorted_cons.mp hs).1

/-- Row length, indexed from zero, as a count of columns. -/
def width (xs : DualPart) (r : ℕ) := xs.countP (fun x ↦ decide (r < x))

@[simp] theorem width_cons (x : ℕ) (xs : DualPart) (r : ℕ) :
    width (x :: xs) r = width xs r + if r < x then 1 else 0 := by
  simp [width, List.countP_cons]

theorem width_split (xs : DualPart) (r : ℕ) :
    width xs r = width xs.tail r + if r < first xs then 1 else 0 := by
  cases xs <;> simp; rfl

/-- True denotes an orthogonal complex Lie algebra. -/
def orthogonal : Kind → Bool
  | .B | .D | .Dstar => true
  | .C | .M | .Cstar => false

/-- The free sign is on an odd row precisely for these three real groups. -/
def oddFree : Kind → Bool
  | .B | .D | .Cstar => true
  | .C | .M | .Dstar => false

def quaternionic : Kind → Bool
  | .Cstar | .Dstar => true
  | _ => false

def Parity (o : Bool) (xs : DualPart) : Prop :=
  if o then PairParity xs.tail else PairParity xs

structure Partition (o : Bool) (xs : DualPart) : Prop where
  sorted : xs.SortedGE
  parity : Parity o xs

theorem pair_sum_even {xs : DualPart} (h : PairParity xs) : xs.sum % 2 = 0 := by
  match xs with
  | [] => rfl
  | [x] => simpa [PairParity] using h
  | x :: y :: zs =>
    have ih := pair_sum_even h.2
    have he := h.1
    simp only [List.sum_cons]
    omega

theorem first_pair {xs : DualPart} (h : PairParity xs) : first xs % 2 = second xs % 2 := by
  match xs with
  | [] => rfl
  | [_] => exact h
  | _ :: _ :: _ => exact h.1

theorem replace_first (h : PairParity xs) (he : c % 2 = first xs % 2) :
    PairParity (c :: xs.tail) := by
  match xs with
  | [] => exact he
  | [_] => exact he.trans h
  | _ :: _ :: _ => exact ⟨he.trans h.1, h.2⟩

/-- The first three heights determine the rest, beginning with the old second
column. This records a padded column even when its height vanishes. -/
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

def Triple.cols (t : Triple) (xs : DualPart) : DualPart :=
  t.a :: t.b :: t.c :: xs.tail

def inserted (k x : ℕ) : Triple := ⟨max k x, k, min k x⟩

def collapsed (o : Bool) (k x : ℕ) : Triple :=
  if x ≤ k then
    if o && (k - x) % 2 == 1 then ⟨k + 1, k - 1, x⟩ else ⟨k, k, x⟩
  else
    if !o && (x - k) % 2 == 1 then ⟨x, k + 1, k - 1⟩ else ⟨x, k, k⟩

def beforeCollapse (k : ℕ) (xs : DualPart) := (inserted k (first xs)).cols xs
def induce (o : Bool) (k : ℕ) (xs : DualPart) := (collapsed o k (first xs)).cols xs
def induceComplex (s : Kind) (k : ℕ) (xs : DualPart) := induce (orthogonal s) k xs

theorem before_sorted (hs : xs.SortedGE) (hk : second xs ≤ k) :
    (beforeCollapse k xs).SortedGE := by
  unfold beforeCollapse inserted Triple.cols
  rw [sorted_cons, sorted_cons, sorted_cons, first_tail]
  exact ⟨le_max_left _ _, min_le_left _ _, le_min hk (second_le_first hs),
    hs.pairwise.tail.sortedGE⟩

/-- The uncollapsed diagram adds two boxes to each of the first k rows. -/
theorem before_rows (k : ℕ) (xs : DualPart) (r : ℕ) :
    width (beforeCollapse k xs) r = width xs r + if r < k then 2 else 0 := by
  rw [width_split xs r]
  simp only [beforeCollapse, inserted, Triple.cols, width_cons]
  split_ifs <;> omega

theorem induce_size (o : Bool) (k : ℕ) (xs : DualPart) (hp : 0 < k) :
    (induce o k xs).sum = xs.sum + 2 * k := by
  rw [sum_split xs]
  cases o <;> simp [induce, collapsed, Triple.cols] <;> split_ifs <;>
    simp <;> omega

theorem induce_sorted (h : Partition o xs) (hk : second xs ≤ k) :
    (induce o k xs).SortedGE := by
  have hs := h.sorted.pairwise.tail.sortedGE
  have h₁ := second_le_first h.sorted
  have h₂ : o = false → first xs % 2 = second xs % 2 := by
    rintro rfl
    exact first_pair h.parity
  unfold induce Triple.cols
  rw [sorted_cons, sorted_cons, sorted_cons, first_tail]
  simp only [first_cons]
  cases o <;> simp [collapsed] at h₂ ⊢ <;> split_ifs <;> simp [hs] <;> omega

theorem induce_parity (hp : 0 < k) (h : Parity o xs) : Parity o (induce o k xs) := by
  cases o with
  | true =>
    change PairParity xs.tail at h
    simp [Parity, induce, collapsed, Triple.cols, PairParity]
    split_ifs <;> simp [h] <;> omega
  | false =>
    change PairParity xs at h
    unfold Parity induce Triple.cols
    simp only [Bool.false_eq_true, ite_false, PairParity]
    refine ⟨?_, replace_first h ?_⟩ <;> simp [collapsed] <;> split_ifs <;> simp <;> omega

theorem induce_partition (hp : 0 < k) (h : Partition o xs) (hk : second xs ≤ k) :
    Partition o (induce o k xs) := ⟨induce_sorted h hk, induce_parity hp h.parity⟩

/-- Dominance of row partitions, expressed by the reversed prefix order on
their transposes. Size is recorded separately in IsCollapse. -/
def Dominates (xs ys : DualPart) : Prop :=
  ∀ j, (xs.take j).sum ≤ (ys.take j).sum

theorem prefix_one (xs : DualPart) : (xs.take 1).sum = first xs := by
  cases xs <;> simp

theorem prefix_two (xs : DualPart) : (xs.take 2).sum = first xs + second xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.take_succ_cons, List.sum_cons, prefix_one]
    rfl

theorem prefix_three (t : Triple) (xs : DualPart) (i : ℕ) :
    ((t.cols xs).take (i + 3)).sum = t.a + t.b + t.c + (xs.tail.take i).sum := by
  simp [Triple.cols, Nat.add_assoc]

theorem inserted_size (k : ℕ) (xs : DualPart) :
    (beforeCollapse k xs).sum = xs.sum + 2 * k := by
  rw [sum_split xs]
  simp [beforeCollapse, inserted, Triple.cols]
  omega

theorem prefix_stable (hp : 0 < k) (o : Bool) (xs : DualPart) (i : ℕ) :
    ((induce o k xs).take (i + 3)).sum = ((beforeCollapse k xs).take (i + 3)).sum := by
  rw [induce, beforeCollapse, prefix_three, prefix_three]
  cases o <;> simp [collapsed, inserted] <;> split_ifs <;> simp <;> omega

theorem dominates_induce (hp : 0 < k) (o : Bool) (xs : DualPart) :
    Dominates (beforeCollapse k xs) (induce o k xs) := by
  intro j
  match j with
  | 0 => exact le_rfl
  | 1 =>
    rw [prefix_one, prefix_one]
    cases o <;> simp [beforeCollapse, inserted, Triple.cols, induce, collapsed] <;>
      split_ifs <;> simp <;> omega
  | 2 =>
    rw [prefix_two, prefix_two]
    cases o <;> simp [beforeCollapse, inserted, Triple.cols, induce, collapsed] <;>
      split_ifs <;> simp <;> omega
  | i + 3 => exact (prefix_stable hp o xs i).ge

/-- In the orthogonal case the first column has the parity of the
total size. In the symplectic case the two-column prefix is even. -/
theorem parity_prefix (h : Parity o xs) :
    (o = true → first xs % 2 = xs.sum % 2) ∧
    (o = false → (first xs + second xs) % 2 = 0) := by
  constructor
  · rintro rfl
    have hh := pair_sum_even (xs := xs.tail) h
    rw [sum_split xs]
    omega
  · rintro rfl
    have hh := first_pair (xs := xs) h
    omega

theorem maximal_induce (hp : 0 < k) (hx : Parity o xs) (hy : Parity o ys)
    (hs : ys.sum = xs.sum + 2 * k) (h : Dominates (beforeCollapse k xs) ys) :
    Dominates (induce o k xs) ys := by
  have h₁ := h 1
  have h₂ := h 2
  rw [prefix_one, prefix_one] at h₁
  rw [prefix_two, prefix_two] at h₂
  simp only [beforeCollapse, inserted, Triple.cols, first_cons, second_cons] at h₁ h₂
  have ho : o = true → first ys % 2 = first xs % 2 := by
    intro he
    have p := (parity_prefix hy).1 he
    have q := (parity_prefix hx).1 he
    omega
  have he := (parity_prefix hy).2
  intro j
  match j with
  | 0 => exact le_rfl
  | 1 =>
    rw [prefix_one, prefix_one]
    cases o <;> simp [induce, collapsed, Triple.cols] at ho he ⊢ <;>
      split_ifs <;> simp <;> omega
  | 2 =>
    rw [prefix_two, prefix_two]
    cases o <;> simp [induce, collapsed, Triple.cols] at ho he ⊢ <;>
      split_ifs <;> simp <;> omega
  | i + 3 => rw [prefix_stable hp]; exact h _

/-- The maximal classical partition below the uncollapsed diagram. -/
structure IsCollapse (o : Bool) (raw out : DualPart) : Prop where
  valid : Partition o out
  size : out.sum = raw.sum
  below : Dominates raw out
  greatest : ∀ ys, Partition o ys → ys.sum = raw.sum → Dominates raw ys → Dominates out ys

/-- Verification of the three-column rule against its CM characterization. -/
theorem induce_isCollapse (h : Partition o xs) (hp : 0 < k) (hk : second xs ≤ k) :
    IsCollapse o (beforeCollapse k xs) (induce o k xs) where
  valid := induce_partition hp h hk
  size := (induce_size o k xs hp).trans (inserted_size k xs).symm
  below := dominates_induce hp o xs
  greatest := fun _ hy hs hm ↦ maximal_induce hp h.parity hy.parity
    (hs.trans (inserted_size k xs)) hm

theorem Dominates.antisymm (h₁ : Dominates xs ys) (h₂ : Dominates ys xs) (i : ℕ) :
    xs.getD i 0 = ys.getD i 0 := by
  have eq (j) := le_antisymm (h₁ j) (h₂ j)
  have hs := eq (i + 1)
  rw [List.take_add_one, List.take_add_one, List.sum_append, List.sum_append, eq i] at hs
  have get (v : Option ℕ) : v.toList.sum = v.getD 0 := by cases v <;> simp
  rw [get, get, Nat.add_left_cancel_iff] at hs
  simpa only [List.getD_eq_getElem?_getD] using hs

theorem IsCollapse.unique {raw : DualPart} (hx : IsCollapse o raw xs)
    (hy : IsCollapse o raw ys) (i : ℕ) : xs.getD i 0 = ys.getD i 0 :=
  (hx.greatest _ hy.valid hy.size hy.below).antisymm
    (hy.greatest _ hx.valid hx.size hx.below) i

/-- A sorted column list represents a diagram even with trailing zeros. -/
def diagram (xs : DualPart) (h : xs.SortedGE) := YoungDiagram.ofColLens xs h

@[simp] theorem column_diagram (h : xs.SortedGE) (j : ℕ) :
    (diagram xs h).colLen j = xs.getD j 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < xs.length
  · rw [List.getElem?_eq_getElem hj]
    exact YoungDiagram.colLen_ofColLens ⟨j, hj⟩
  rw [List.getElem?_eq_none (by omega), Option.getD_none]
  by_contra! hn
  have hc := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hn)
  simp only [diagram, YoungDiagram.ofColLens, YoungDiagram.mem_transpose,
    YoungDiagram.mem_ofRowLens, Prod.swap] at hc
  exact hj hc.choose

theorem diagram_eq (h : xs.SortedGE) (g : ys.SortedGE)
    (he : ∀ i, xs.getD i 0 = ys.getD i 0) : diagram xs h = diagram ys g := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, column_diagram, he]

theorem width_iff (h : xs.SortedGE) (i j : ℕ) : j < width xs i ↔ i < xs.getD j 0 := by
  induction xs generalizing j with
  | nil => simp [width]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := sorted_cons.mp h
    have hw := ih hs 0
    change 0 < width xs i ↔ i < first xs at hw
    cases j with
    | zero =>
      rw [width_cons, List.getD_cons_zero]
      split_ifs <;> omega
    | succ j =>
      rw [width_cons, List.getD_cons_succ, ← ih hs]
      split_ifs <;> omega

@[simp] theorem row_diagram (h : xs.SortedGE) (i : ℕ) :
    (diagram xs h).rowLen i = width xs i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
    column_diagram, width_iff h]

theorem card_diagram (h : xs.SortedGE) : (diagram xs h).card = xs.sum := by
  rw [← YoungDiagram.sum_colLens_eq_card]
  have he (j) : (diagram xs h).colLens.getD j 0 = xs.getD j 0 :=
    ((diagram xs h).colLens_getD j).trans (column_diagram h j)
  have imp (as bs : List ℕ) (eq : ∀ i, as.getD i 0 = bs.getD i 0) : as.sum = bs.sum := by
    induction as generalizing bs with
    | nil =>
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        rw [List.sum_cons, ← ih (fun j ↦ eq (j + 1)), ← show 0 = b from eq 0, zero_add]
    | cons a as ih =>
      rw [List.sum_cons, sum_split bs, show a = first bs from eq 0, ih bs.tail]
      intro j
      cases bs with
      | nil => exact eq (j + 1)
      | cons _ _ => exact eq (j + 1)
  exact imp _ _ he

theorem Partition.nilpotent (h : Partition o xs) (j : ℕ) :
    Even ((diagram xs h.sorted).rowLens.count (2 * j + o.toNat + 1)) := by
  have he : xs.getD (2 * j + o.toNat) 0 % 2 =
      xs.getD (2 * j + o.toNat + 1) 0 % 2 := by
    cases o with
    | false => exact PairParity.getD h.parity j
    | true =>
      cases xs with
      | nil => rfl
      | cons _ _ => exact PairParity.getD h.parity j
  rw [YoungDiagram.row_count_eq_columns, column_diagram, column_diagram, Nat.even_iff]
  omega

theorem IsCollapse.unique_diagram {raw : DualPart} (hx : IsCollapse o raw xs)
    (hy : IsCollapse o raw ys) :
    diagram xs hx.valid.sorted = diagram ys hy.valid.sorted :=
  diagram_eq _ _ (hx.unique hy)

/-- For a quaternionic signed input, κ and the number of rows are even.
The two branches give the same unsigned shape in precisely the range needed. -/
theorem signed_compatibility (s : Kind)
    (hq : quaternionic s → k % 2 = 0 ∧ first xs % 2 = 0) :
    induce (oddFree s) k xs = induceComplex s k xs := by
  cases s <;> try rfl
  all_goals
    obtain ⟨h₁, h₂⟩ := hq rfl
    simp [induceComplex, orthogonal, oddFree, induce, collapsed]
    split_ifs <;> first | rfl | omega

/-- The complex C* partition (2) has no signed C* representative.
At κ=2 the two prescriptions disagree, and the unadjusted diagram is
already symplectic. -/
theorem Cstar_example :
    let raw := beforeCollapse 2 [1,1]
    let actual := induceComplex .Cstar 2 [1,1]
    let old := induce (oddFree .Cstar) 2 [1,1]
    actual = [2,2,1,1] ∧ [width actual 0, width actual 1, width actual 2] = [4,2,0] ∧
    old = [3,1,1,1] ∧ [width old 0, width old 1, width old 2] = [4,1,1] ∧
    IsCollapse false raw actual ∧ ¬ IsCollapse false raw old := by
  have h := induce_isCollapse (o := false) (k := 2) (xs := [1,1])
    ⟨by simp [List.sortedGE_iff_pairwise], by simp [Parity, PairParity]⟩ (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, h, ?_⟩
  intro he
  have := h.unique he 0
  exact absurd this (by decide)

end BMSZ.Orbit
