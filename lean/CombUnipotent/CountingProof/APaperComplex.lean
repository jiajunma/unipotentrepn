import CombUnipotent.Orbit.Mixed

/-! # The combinatorial count in Counting §2.9

The input is the full list of rows and the complex rank. No real form,
painting, or choice of sign for the terminal label of B is an index here.
The count for type D is per orbit, including when the partition is very even.
-/

namespace BMSZ.Counting.ComplexGroups

open Orbit DualPart

/-- The five labels of §2.9. M uses the metaplectic dual. -/
inductive Label
  | A | B | C | D | M
  deriving DecidableEq

/-- Only the four orthogonal and symplectic cases use primitive pairs. -/
def Label.root : Label → Option RootType
  | .A => none
  | .B => some .Bplus
  | .C => some .C
  | .D => some .D
  | .M => some .M

variable {s : Label} {xs g b : DualPart} {γ : RootType} {n k : ℕ}

/-- The partition is supplied without sorting or deletion of zeros. -/
def Valid (s : Label) (n : ℕ) (xs : DualPart) : Prop :=
  match s.root with
  | none => xs.SortedGE ∧ (∀ x ∈ xs, 0 < x) ∧ xs.sum = n
  | some γ => DualOrbit xs γ ∧ xs.sum / 2 = n

theorem valid_A (n : ℕ) (xs : DualPart) :
    Valid .A n xs ↔ xs.SortedGE ∧ (∀ x ∈ xs, 0 < x) ∧ xs.sum = n := Iff.rfl

theorem valid_classical (hs : s.root = some γ) :
    Valid s n xs ↔ xs.SortedGE ∧ (∀ x ∈ xs, 0 < x) ∧
      xs.sum = 2*n + (if γ = .C then 1 else 0) ∧
      ∀ d ∈ xs, d%2 = badParity γ → xs.count d % 2 = 0 := by
  rw [Valid,hs]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h.sorted,h.positive,by have := h.size; omega,fun k _ ↦ h.pairs k⟩
  · rintro ⟨ht,hp,hd,hc⟩
    have hi : (if γ = .C then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    refine ⟨⟨ht,hp,by omega,?_⟩,by omega⟩
    intro k hk
    by_cases hm : k ∈ xs
    · exact hc k hm hk
    · rw [List.count_eq_zero.mpr hm]

instance (s : Label) (n : ℕ) (xs : DualPart) : Decidable (Valid s n xs) := by
  cases h : s.root with
  | none => rw [Valid,h]; infer_instance
  | some γ => exact decidable_of_iff _ (valid_classical h).symm

/-- Primitive pairs are taken after (2.9). Type A uses the empty set. -/
def pairs (s : Label) (xs : DualPart) : PPSet :=
  match s.root with
  | none => ∅
  | some γ => primitivePairs (goodRows xs γ) γ

def indices (s : Label) (xs : DualPart) : Finset PPSet := (pairs s xs).powerset

def count (s : Label) (xs : DualPart) : ℕ := 2 ^ (pairs s xs).card

/-- The input test comes before extracting any good rows. -/
def count? (s : Label) (n : ℕ) (xs : DualPart) : Option ℕ :=
  if Valid s n xs then some (count s xs) else none

theorem indices_A (xs : DualPart) : indices .A xs = {∅} := by
  simp [indices,pairs,Label.root]

theorem indices_eq (hs : s.root = some γ) (xs : DualPart) :
    indices s xs = selections (goodRows xs γ) γ := by
  rw [indices,pairs,hs]
  rfl

theorem card_indices (s : Label) (xs : DualPart) :
    Nat.card ↥(indices s xs) = count s xs := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,indices,Finset.card_powerset]
  rfl

theorem count?_spec :
    count? s n xs = some k ↔ Valid s n xs ∧ Nat.card ↥(indices s xs) = k := by
  rw [card_indices]
  by_cases h : Valid s n xs <;> simp [count?,h]

theorem count?_none : count? s n xs = none ↔ ¬ Valid s n xs := by simp [count?]

theorem count?_positive :
    (∃ k, count? s n xs = some k ∧ 0 < k) ↔ Valid s n xs := by
  have hpos : 0 < count s xs := by unfold count; positivity
  by_cases h : Valid s n xs <;> simp [count?,h,hpos]

theorem count?_A : count? .A n xs = some 1 ↔ Valid .A n xs := by
  rw [count?_spec,indices_A]
  simp

theorem count?_classical (hs : s.root = some γ) (hv : Valid s n xs) :
    count? s n xs = some (2 ^ (primitivePairs (goodRows xs γ) γ).card) := by
  rw [count?_spec,indices_eq hs,Nat.card_eq_fintype_card,Fintype.card_coe,card_selections]
  exact ⟨hv,rfl⟩

theorem canonical (hs : s.root = some γ) (hv : Valid s n xs) :
    DualOrbit xs γ ∧ xs.sum / 2 = n := by simpa only [Valid,hs] using hv

/-- The rank of the general linear block and that of the remaining group
add up to n, and the smaller partition is an admissible input. -/
theorem reduction_valid (hs : s.root = some γ) (hv : Valid s n xs) :
    let g := goodRows xs γ
    let b := glColumns xs γ
    glRaw g b = xs ∧ Valid .A b.sum b ∧ g.sum / 2 + b.sum = n ∧
      OrbitInput g γ ∧ Valid s (n - b.sum) g := by
  obtain ⟨h,hn⟩ := canonical hs hv
  have hd := h.dimension
  have hg := h.good
  dsimp only
  refine ⟨h.decomposition,⟨h.gl_sorted,fun k hk ↦ (h.gl k hk).1,rfl⟩,by omega,hg,?_⟩
  rw [Valid,hs]
  refine ⟨⟨hg.sorted,hg.positive,by have := h.size; omega,?_⟩,by omega⟩
  intro k hk
  have hm : k ∉ goodRows xs γ := by
    intro hm
    have := hg.row_mod k hm
    have := badParity_add γ
    omega
  rw [List.count_eq_zero.mpr hm]

/-- Conversely, every legal pair of blocks is realized by one mixed
input. This is an existence-and-uniqueness criterion for the split itself. -/
theorem valid_split_iff (hs : s.root = some γ) :
    Valid s n xs ↔ ∃! gb : DualPart × DualPart,
      OrbitInput gb.1 γ ∧ Valid .A gb.2.sum gb.2 ∧
      (∀ k ∈ gb.2, k%2 = badParity γ) ∧
      gb.1.sum/2 + gb.2.sum = n ∧ glRaw gb.1 gb.2 = xs := by
  constructor
  · intro hv
    have h := (canonical hs hv).1
    have hr := reduction_valid hs hv
    refine ⟨(goodRows xs γ,glColumns xs γ),⟨h.good,hr.2.1,fun k hk ↦ (h.gl k hk).2,
      hr.2.2.1,h.decomposition⟩,?_⟩
    rintro ⟨g,b⟩ ⟨hg,hb,hp,_,he⟩
    obtain ⟨h₁,h₂⟩ := h.unique hg ((valid_A ..).mp hb).1 hp he
    exact (Prod.ext h₁ h₂).symm
  · rintro ⟨⟨g,b⟩,⟨hg,hb,_,hn,he⟩,_⟩
    change glRaw g b = xs at he
    change g.sum/2 + b.sum = n at hn
    change OrbitInput g γ at hg
    have hd : g.sum % 2 = (if γ = .C then 1 else 0) := by
      rw [uniform_sum_mod hg.row_mod]
      cases γ <;> simp [oddRows]
      · exact hg.length_C rfl
      · exact hg.length_D rfl
    rw [valid_classical hs,← he]
    refine ⟨glRaw_sorted ..,glRaw_pos hg.positive ((valid_A ..).mp hb).2.1,
      by rw [glRaw_sum]; omega,?_⟩
    intro k _ hk
    have hm : k ∉ g := by
      intro hm
      have := hg.row_mod k hm
      have := badParity_add γ
      omega
    rw [(glRaw_perm g b).count_eq,List.count_append,List.count_append,List.count_eq_zero.mpr hm]
    omega

/-- The actual parameter sets are unchanged by the reduction. -/
theorem reduction_indices (hs : s.root = some γ) (xs : DualPart) :
    indices s xs = indices s (goodRows xs γ) := by
  rw [indices_eq hs,indices_eq hs]
  have he : goodRows (goodRows xs γ) γ = goodRows xs γ := by
    exact List.filter_eq_self.mpr fun _ hk ↦ beq_iff_eq.mpr (mem_parityRows.mp hk).2
  rw [he]

theorem reduction (hs : s.root = some γ) (hv : Valid s n xs) :
    count? s n xs = count? s (n - (glColumns xs γ).sum) (goodRows xs γ) := by
  have hr := (reduction_valid hs hv).2.2.2.2
  rw [count?,count?,ite_eq_left hv,ite_eq_left hr,← card_indices,← card_indices,
    reduction_indices hs xs]

/-- Any legal split gives the same numerical answer, including when
the good part is empty. -/
theorem count?_of_split (hs : s.root = some γ) (hv : Valid s n xs)
    (hg : OrbitInput g γ) (hb : b.SortedGE)
    (hp : ∀ k ∈ b, k%2 = badParity γ) (he : glRaw g b = xs) :
    count? s n xs = some (2 ^ (primitivePairs g γ).card) := by
  rw [count?_classical hs hv,((canonical hs hv).1.unique hg hb hp he).1]

theorem count?_one_iff (hs : s.root = some γ) (hv : Valid s n xs) :
    count? s n xs = some 1 ↔
      let g := goodRows xs γ
      ∀ j, row g (γ.pairStart j + 1) < row g (γ.pairStart j) →
        oddRows γ = true ∧ row g (γ.pairStart j + 1) = 0 := by
  have hg := (canonical hs hv).1.good.parity
  rw [count?_classical hs hv,Option.some.injEq]
  have hp (k : ℕ) : 2^k = (1 : ℕ) ↔ k = 0 := by
    cases k with
    | zero => simp
    | succ k =>
      have hx : 0 < (2 : ℕ)^k := by positivity
      rw [pow_succ]
      omega
  rw [hp,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  dsimp only
  apply forall_congr'
  intro j
  rw [mem_primitivePairs_of_goodParity hg]
  cases oddRows γ <;> simp

/-- In type D a very-even partition gives one index per orbit. -/
theorem count?_very_even (hv : Valid .D n xs) (he : ∀ x ∈ xs, x % 2 = 0) :
    count? .D n xs = some 1 := by
  rw [count?_classical (γ := .D) rfl hv,very_even_good_empty.mp he]
  simp [primitivePairs,regular]

end BMSZ.Counting.ComplexGroups
