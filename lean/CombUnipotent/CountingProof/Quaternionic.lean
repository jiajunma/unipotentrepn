import CombUnipotent.MYD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-!
# Quaternionic painted bipartitions

[BMSZb] Definitions 2.8 and 2.24 and §10. Each column is described by its
layer boundaries. The common dot height is forced on the left in C*.
In D* the common dot height is the free parameter. The two descriptions
exchange under the naive descent. No new constructors of RootType are needed.
-/

namespace Quaternionic

variable {n : ℕ} {a b : Fin n → ℕ} {m : ℕ}

/-- The first row of pair i is 2 bᵢ + 1. Its second row is 2 aᵢ − 1 with
truncated subtraction at the final unpaired row. In D* omit the leading row. -/
def Ordered (a b : Fin n → ℕ) : Prop :=
  ∀ i, a i ≤ b i + 1

/-- Across consecutive pairs, the lower row of a pair is at least as large as
the upper row of every later pair. We need only the weak column inequality. -/
def Separated (a b : Fin n → ℕ) : Prop :=
  ∀ i j, i < j → b j ≤ a i

/-- A positive balanced pair is exactly aᵢ = bᵢ + 1 in these coordinates. -/
def Quasi (a b : Fin n → ℕ) : Prop :=
  ∀ i, a i ≠ b i + 1

/-- Conversion of the within-pair inequalities from the original row lengths. -/
theorem ordered_rows :
    Ordered a b ↔ ∀ i, 2 * a i - 1 ≤ 2 * b i + 1 := by
  unfold Ordered
  constructor <;> intro h i <;> have := h i <;> omega

/-- A quasi-distinguished ordered pair has no overlap of its two heights. -/
theorem Ordered.le (h : Ordered a b) (hq : Quasi a b) : ∀ i, a i ≤ b i := by
  intro i
  have := h i
  have := hq i
  omega

/-- The separation used below follows from the ordering between row pairs. -/
theorem separated_rows (h : ∀ i j, i < j → 2 * b j + 1 ≤ 2 * a i - 1) :
    Separated a b := by
  intro i j hij
  have := h i j hij
  omega

/-- In D*, m is the height attached to the leading row. Prepend m to the
left heights from the pairs. The last (zero) height is implicit. -/
def leftD (m : ℕ) (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Fin.cons (α := fun _ ↦ ℕ) m a) i.castSucc

/-- In C* a is the left (all-dot) column height, and b the right height.
The right column is dots, then s up to t, then r. The two row bounds
are the horizontal-strip conditions for s and r respectively. -/
@[ext] structure CStar (a b : Fin n → ℕ) where
  t : Fin n → ℕ
  lo : ∀ i, a i ≤ t i
  hi : ∀ i, t i ≤ b i
  s_strip : ∀ i j, i < j → t j ≤ a i
  r_strip : ∀ i j, i < j → b j ≤ t i

/-- In D* the left column has s after the shared dots, and the right one
has r. The s strip says that the next left height aᵢ is at most tᵢ. -/
@[ext] structure DStar (m : ℕ) (a b : Fin n → ℕ) where
  t : Fin n → ℕ
  left : ∀ i, t i ≤ leftD m a i
  right : ∀ i, t i ≤ b i
  s_strip : ∀ i, a i ≤ t i
  r_strip : ∀ i j, i < j → b j ≤ t i

/-- Read the right column of the C* painting, with row numbering from zero. -/
def CStar.rightSymbol (τ : CStar a b) (i : Fin n) (j : ℕ) : DRCSymbol :=
  if j < a i then .dot else if j < τ.t i then .s else .r

/-- The two D* columns have the same initial segment of dots. -/
def DStar.symbol (τ : DStar m a b) (side : Side) (i : Fin n) (j : ℕ) : DRCSymbol :=
  if j < τ.t i then .dot else if side = .L then .s else .r

noncomputable instance : Fintype (CStar a b) :=
  Fintype.ofInjective (fun τ i ↦ (⟨τ.t i, τ.lo i, τ.hi i⟩ : Set.Icc (a i) (b i))) <| by
    intro τ σ h
    exact CStar.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

noncomputable instance : Fintype (DStar m a b) :=
  Fintype.ofInjective (fun τ i ↦ (⟨τ.t i, τ.s_strip i, τ.right i⟩ : Set.Icc (a i) (b i))) <| by
    intro τ σ h
    exact DStar.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

/-- Left height attached to a pair, including the change in (10.1) and (10.2). -/
def markedA (a b : Fin n → ℕ) (s : Finset (Fin n)) (i : Fin n) : ℕ :=
  if i ∈ s then b i + 1 else a i

/-- Right height attached to a pair in §8.3. -/
def markedB (a b : Fin n → ℕ) (s : Finset (Fin n)) (i : Fin n) : ℕ :=
  if i ∈ s then a i - 1 else b i

private theorem unmarked {s : Finset (Fin n)} (h : Ordered a b)
    (hle : ∀ i, markedA a b s i ≤ markedB a b s i) :
    s = ∅ ∧ Quasi a b := by
  have hs : s = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
    have := h i
    have hh := hle i
    simp only [markedA, markedB, if_pos hi] at hh
    omega
  subst s
  refine ⟨rfl, fun i ↦ ?_⟩
  have hh := hle i
  simp [markedA, markedB] at hh
  omega

/-- Proposition 10.1 for C*. Equal dot sets forbid an oversized left column. -/
theorem prop_10_1_CStar {s : Finset (Fin n)} (h : Ordered a b)
    (τ : CStar (markedA a b s) (markedB a b s)) : s = ∅ ∧ Quasi a b :=
  unmarked h fun i ↦ (τ.lo i).trans (τ.hi i)

/-- Proposition 10.1 for D*. The next left column fits in the current dot block. -/
theorem prop_10_1_DStar {s : Finset (Fin n)} (h : Ordered a b)
    (τ : DStar m (markedA a b s) (markedB a b s)) : s = ∅ ∧ Quasi a b :=
  unmarked h fun i ↦ (τ.s_strip i).trans (τ.right i)

/-- The disjoint union over markings reduces to its empty component. This also
applies after restricting to an individual signature or to primitive markings. -/
def emptyComponent (F : Finset (Fin n) → Type) (h : ∀ s, F s → s = ∅) :
    (Σ s, F s) ≃ F ∅ where
  toFun x := (h x.1 x.2) ▸ x.2
  invFun t := ⟨∅, t⟩
  left_inv := by
    rintro ⟨s, t⟩
    have := h s t
    subst s
    rfl
  right_inv _ := rfl

/-- The disjoint union statement of Proposition 10.1 for C*. -/
def unmarkedC (h : Ordered a b) :
    (Σ s, CStar (markedA a b s) (markedB a b s)) ≃ CStar a b := by
  have e := emptyComponent (fun s ↦ CStar (markedA a b s) (markedB a b s))
    (fun _ τ ↦ (prop_10_1_CStar h τ).1)
  simpa [show markedA a b ∅ = a from by funext i; simp [markedA],
    show markedB a b ∅ = b from by funext i; simp [markedB]] using e

/-- The disjoint union statement of Proposition 10.1 for D*. -/
def unmarkedD (m : ℕ) (h : Ordered a b) :
    (Σ s, DStar m (markedA a b s) (markedB a b s)) ≃ DStar m a b := by
  have e := emptyComponent (fun s ↦ DStar m (markedA a b s) (markedB a b s))
    (fun _ τ ↦ (prop_10_1_DStar h τ).1)
  simpa [show markedA a b ∅ = a from by funext i; simp [markedA],
    show markedB a b ∅ = b from by funext i; simp [markedB]] using e

/-- Proposition 10.8(a). Dropping the first left column of D* leaves the
right r strip unchanged. It determines the old common dot heights. -/
def descentD (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i) :
    DStar m a b ≃ CStar a b where
  toFun τ := ⟨τ.t, τ.s_strip, τ.right, fun i j hij ↦ (τ.right j).trans (hs i j hij), τ.r_strip⟩
  invFun σ := ⟨σ.t, fun i ↦ (σ.hi i).trans (hl i), σ.hi, σ.lo, σ.r_strip⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The r positions on the right are exactly those retained in Lemma 10.5. -/
theorem descentD_r (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    (τ : DStar m a b) (i : Fin n) (j : ℕ) :
    ((descentD hs hl) τ).rightSymbol i j = .r ↔ τ.symbol .R i j = .r := by
  have := τ.s_strip i
  simp [CStar.rightSymbol, DStar.symbol, descentD]
  by_cases h : j < τ.t i <;> by_cases h' : j < a i <;> simp [h, h'] <;> omega


/-- The positive and negative coordinates of (2.17) for C*. -/
def CStar.p (τ : CStar a b) : ℕ := ∑ i, (2 * a i + 2 * (b i - τ.t i))

/-- The s blocks contribute to the second coordinate. -/
def CStar.q (τ : CStar a b) : ℕ := ∑ i, (2 * a i + 2 * (τ.t i - a i))

/-- Signature of D* in (2.17). The two coordinates equal the number of cells. -/
def DStar.signature (_ : DStar m a b) : ℕ × ℕ :=
  let size := m + ∑ i, (a i + b i)
  (size, size)

/-- Remove the first pair of rows of the dual diagram. -/
def drop (a : Fin (n + 1) → ℕ) : Fin n → ℕ := fun i ↦ a i.succ

section FirstColumn

variable {a b : Fin (n + 1) → ℕ}

theorem Separated.rest (hs : Separated a b) :
    Separated (Quaternionic.drop a) (Quaternionic.drop b) :=
  fun i j hij ↦ hs i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

theorem Separated.left (hs : Separated a b) :
    ∀ i, drop b i ≤ leftD (a 0) (drop a) i := by
  intro i
  have he : Fin.cons (α := fun _ ↦ ℕ) (a 0) (drop a) = a := Fin.cons_self_tail a
  rw [leftD, he]
  exact hs _ _ Fin.castSucc_lt_succ

/-- Lemma 10.4 in type C*. The common dot height after descent is the
old boundary between s and r in each surviving right column. -/
def descentC (hs : Separated a b) (τ : CStar a b) : DStar (a 0) (drop a) (drop b) :=
  ⟨drop τ.t, fun i ↦ (τ.hi i.succ).trans (hs.left i),
    fun i ↦ τ.hi i.succ, fun i ↦ τ.lo i.succ,
    fun i j hij ↦ τ.r_strip i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩

/-- Lemma 10.4 preserves the right r strip after deleting its first column. -/
theorem descentC_r (hs : Separated a b) (τ : CStar a b) (i : Fin n) (j : ℕ) :
    (descentC hs τ).symbol .R i j = .r ↔ τ.rightSymbol i.succ j = .r := by
  have := τ.lo i.succ
  simp [CStar.rightSymbol, DStar.symbol, descentC, drop]
  split_ifs <;> simp <;> omega

/-- The tail in (10.7) has k cells, s above r. Record its number of r's. -/
def tail (τ : CStar a b) : Fin (b 0 - a 0 + 1) :=
  ⟨b 0 - τ.t 0, by have := τ.lo 0; omega⟩

/-- The explicit inverse of the C* double descent with tail. -/
def prepend (hs : Separated a b) (h : a 0 ≤ b 0)
    (σ : CStar (drop a) (drop b)) (u : Fin (b 0 - a 0 + 1)) : CStar a b where
  t := Fin.cons (α := fun _ ↦ ℕ) (b 0 - u.val) σ.t
  lo := by
    intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; omega
    | succ i => rw [Fin.cons_succ]; exact σ.lo i
  hi := by
    intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact Nat.sub_le _ _
    | succ i => rw [Fin.cons_succ]; exact σ.hi i
  s_strip := by
    intro i j hij
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ hij)
    | succ j =>
      rw [Fin.cons_succ]
      exact (σ.hi j).trans (hs i _ hij)
  r_strip := by
    intro i j hij
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; have := hs 0 j hij; omega
    | succ i =>
      rw [Fin.cons_succ]
      exact (hs _ _ hij).trans (σ.lo i)

/-- Proposition 10.9(a) for C*. The two descents forget only the first cut. -/
def doubleDescent (hs : Separated a b) (h : a 0 ≤ b 0) :
    CStar a b ≃ CStar (drop a) (drop b) × Fin (b 0 - a 0 + 1) where
  toFun τ := (descentD hs.rest hs.left (descentC hs τ), tail τ)
  invFun x := prepend hs h x.1 x.2
  left_inv τ := by
    apply CStar.ext
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [prepend, Fin.cons_zero, tail]
      have := τ.hi 0
      omega
    | succ i => simp only [prepend, Fin.cons_succ]; rfl
  right_inv := by
    rintro ⟨σ, u⟩
    apply Prod.ext
    · apply CStar.ext
      funext i
      exact Fin.cons_succ (α := fun _ ↦ ℕ) (b 0 - u.val) σ.t i
    · apply Fin.ext
      simp only [tail, prepend, Fin.cons_zero]
      omega

/-- The common shift 2a₀ is r₂ + 1 for a full pair and zero for a singleton. -/
theorem doubleDescent_signature (hs : Separated a b) (h : a 0 ≤ b 0) (τ : CStar a b) :
    τ.p = 2 * a 0 + 2 * (tail τ).val + (doubleDescent hs h τ).1.p ∧
    τ.q = 2 * a 0 + 2 * (b 0 - a 0 - (tail τ).val) + (doubleDescent hs h τ).1.q := by
  constructor
  · rw [CStar.p, Fin.sum_univ_succ]
    rfl
  · rw [CStar.q, Fin.sum_univ_succ]
    have he : τ.t 0 - a 0 = b 0 - a 0 - (tail τ).val := by
      have := τ.lo 0
      have := τ.hi 0
      change τ.t 0 - a 0 = b 0 - a 0 - (b 0 - τ.t 0)
      omega
    rw [he]
    rfl

/-- Corollary 10.10 for C*. Even one signature coordinate suffices. -/
theorem descentC_injective (hs : Separated a b) {τ σ : CStar a b}
    (he : descentC hs τ = descentC hs σ) (hp : τ.p = σ.p) : τ = σ := by
  have h := (τ.lo 0).trans (τ.hi 0)
  have h₁ : (doubleDescent hs h τ).1 = (doubleDescent hs h σ).1 :=
    congrArg (descentD hs.rest hs.left) he
  rw [(doubleDescent_signature hs h τ).1, (doubleDescent_signature hs h σ).1, h₁] at hp
  apply (doubleDescent hs h).injective
  apply Prod.ext h₁
  change tail τ = tail σ
  exact Fin.ext (by omega)

end FirstColumn

section GeneratingFunctions

variable {R : Type*} [CommSemiring R]

/-- The tail polynomial νₖ in §10.6. -/
def nu (k : ℕ) (x y : R) : R :=
  ∑ i : Fin (k + 1), x ^ (2 * i.val) * y ^ (2 * (k - i.val))

/-- Signature generating function of actual C* cuts, evaluated in any
commutative semiring. Both the polynomial and its evaluations are covered. -/
noncomputable def series (a b : Fin n → ℕ) (x y : R) : R :=
  ∑ τ : CStar a b, x ^ τ.p * y ^ τ.q

/-- Proposition 10.13, general first-pair identity. When a₀ > 0 the
parameters are 2a₀ = r₂ + 1 and k = b₀ − a₀ = (r₁ − r₂)/2 − 1. -/
theorem prop_10_13_step {a b : Fin (n + 1) → ℕ} (hs : Separated a b)
    (h : a 0 ≤ b 0) (x y : R) :
    series a b x y =
      (x * y) ^ (2 * a 0) * nu (b 0 - a 0) x y * series (drop a) (drop b) x y := by
  let e := doubleDescent hs h
  unfold series nu
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he := doubleDescent_signature hs h (e.symm (σ, i))
  change (e.symm (σ, i)).p = 2 * a 0 + 2 * (e (e.symm (σ, i))).2.val +
      (e (e.symm (σ, i))).1.p ∧
    (e.symm (σ, i)).q = 2 * a 0 + 2 * (b 0 - a 0 - (e (e.symm (σ, i))).2.val) +
      (e (e.symm (σ, i))).1.q at he
  simp only [e.apply_symm_apply] at he
  rw [he.1, he.2, mul_pow, pow_add, pow_add, pow_add, pow_add]
  simp only [mul_comm, mul_left_comm, mul_assoc]

private instance emptyUnique (a b : Fin 0 → ℕ) : Unique (CStar a b) where
  default := ⟨a, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  uniq _ := CStar.ext (funext fun i ↦ Fin.elim0 i)

/-- Empty column list used in the singleton case. -/
theorem series_empty (a b : Fin 0 → ℕ) (x y : R) : series a b x y = 1 := by
  rw [series, Fintype.sum_unique]
  simp [CStar.p, CStar.q]

/-- Proposition 10.13 when r₂ = 0, so k = (r₁ − 1)/2. -/
theorem prop_10_13_singleton (a b : Fin 1 → ℕ) (ha : a 0 = 0) (x y : R) :
    series a b x y = nu (b 0) x y := by
  have hs : Separated a b := fun _ _ hij ↦ by omega
  rw [prop_10_13_step (n := 0) hs (by omega), series_empty, ha]
  simp

/-- Proposition 10.14. The C* signature is unrestricted after descent from D*. -/
theorem prop_10_14 (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i) :
    Fintype.card (DStar m a b) = series a b (1 : ℕ) 1 := by
  rw [Fintype.card_congr (descentD hs hl)]
  simp [series]

end GeneratingFunctions

/-! ## Quaternionic signed diagrams, [BMSZ] §11.6

For C* the dual column heights are 2b₀, 2a₀, 2b₁, 2a₁, ...
For D* prepend 2m. By Definition 9.1 the rows of multiplicity 2(bᵢ − aᵢ)
split into two even entries. The other multiplicities split equally.
-/

/-- Half the positive multiplicity in each freely signed row. A balanced
pair gives an empty factor, including the case bᵢ = 0, aᵢ = 1. -/
abbrev Splits (a b : Fin n → ℕ) := (i : Fin n) → Fin (b i + 1 - a i)

/-- The C* diagram correspondence of Proposition 11.18 in half multiplicities.
Its inverse reads the number of r entries in each column. -/
def cycleC (hs : Separated a b) : CStar a b ≃ Splits a b where
  toFun τ i := ⟨b i - τ.t i, by have := τ.lo i; have := τ.hi i; omega⟩
  invFun r := {
    t := fun i ↦ b i - (r i).val
    lo := fun i ↦ by have := (r i).isLt; omega
    hi := fun i ↦ Nat.sub_le _ _
    s_strip := fun i j hij ↦ (Nat.sub_le _ _).trans (hs i j hij)
    r_strip := fun i j hij ↦ by have := (r i).isLt; have := hs i j hij; omega
  }
  left_inv τ := by
    apply CStar.ext
    funext i
    change b i - (b i - τ.t i) = τ.t i
    have := τ.hi i
    omega
  right_inv r := by
    funext i
    apply Fin.ext
    change b i - (b i - (r i).val) = (r i).val
    have := (r i).isLt
    omega

/-- The D* correspondence has the same free multiplicities as its descent. -/
def cycleD (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i) :
    DStar m a b ≃ Splits a b :=
  (descentD hs hl).trans (cycleC hs)

/-- The leading height, including the empty list of columns. -/
def first : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, b => b 0

/-- The row pairs in order of increasing length, padded with a final equal
pair (zero for the usual terminal shape). -/
def rowsC : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → ILS
  | 0, _, _, _ => []
  | _ + 1, a, b, r =>
    let d := a 0 - first (drop b)
    ((2 * r 0 : ℕ), (2 * (b 0 - a 0 - r 0) : ℕ)) ::
      (d, d) :: rowsC (drop a) (drop b) (drop r)

/-- The D* diagram has one extra equal pair at row length one. -/
def rowsD (m : ℕ) (a b r : Fin n → ℕ) : ILS :=
  let d := m - first b
  (d, d) :: rowsC a b r

/-- Explicit list of marked row pairs of C*. -/
def CStar.diagram (τ : CStar a b) : ILS := rowsC a b fun i ↦ b i - τ.t i

/-- Explicit list of marked row pairs of D*. -/
def DStar.diagram (τ : DStar m a b) : ILS := rowsD m a b fun i ↦ b i - τ.t i

/-- The split data can be read back from the odd rows. -/
theorem rowsC_injective (a b : Fin n → ℕ) : Function.Injective (rowsC a b) := by
  induction n with
  | zero => exact fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i
  | succ n ih =>
    intro r s he
    simp only [rowsC, List.cons.injEq, Prod.mk.injEq] at he
    have ht := ih _ _ he.2.2
    funext i
    cases i using Fin.cases with
    | zero => have := he.1.1; omega
    | succ i => exact congrFun ht i

/-- Every C* split has a unique preimage under the actual row-list map. -/
theorem diagramC_unique (hs : Separated a b) (r : Splits a b) :
    ∃! τ : CStar a b, τ.diagram = rowsC a b (fun i ↦ (r i).val) := by
  refine ⟨(cycleC hs).symm r, ?_, ?_⟩
  · change rowsC a b (fun i ↦ (cycleC hs ((cycleC hs).symm r) i).val) = _
    rw [Equiv.apply_symm_apply]
  · intro τ he
    apply (cycleC hs).injective
    rw [Equiv.apply_symm_apply]
    funext i
    exact Fin.ext (congrFun (rowsC_injective a b he) i)

/-- Every D* split has a unique preimage under the actual row-list map. -/
theorem diagramD_unique (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    (r : Splits a b) :
    ∃! τ : DStar m a b, τ.diagram = rowsD m a b (fun i ↦ (r i).val) := by
  refine ⟨(cycleD hs hl).symm r, ?_, ?_⟩
  · change rowsD m a b (fun i ↦ (cycleD hs hl ((cycleD hs hl).symm r) i).val) = _
    rw [Equiv.apply_symm_apply]
  · intro τ he
    apply (cycleD hs hl).injective
    rw [Equiv.apply_symm_apply]
    funext i
    exact Fin.ext (congrFun (rowsC_injective a b (List.cons.inj he).2) i)

/-- Proposition 11.19 in list form. Equal D* outputs have equal descents. -/
theorem descentD_eq (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    {τ σ : DStar m a b} (he : τ.diagram = σ.diagram) :
    descentD hs hl τ = descentD hs hl σ := by
  have hr := rowsC_injective a b (List.cons.inj he).2
  apply (cycleC hs).injective
  funext i
  exact Fin.ext (congrFun hr i)

/-- Lemma 11.22(a) for the two successive column cuts. -/
theorem augment_CStar {a b : Fin (n + 1) → ℕ} (hs : Separated a b) (τ : CStar a b) :
    τ.diagram =
      ILS.augment ((2 * (tail τ).val : ℕ), (2 * (b 0 - a 0 - (tail τ).val) : ℕ))
        (descentC hs τ).diagram := rfl

/-- Lemma 11.22(b). Here m − b₀ is half the first column difference. -/
theorem augment_DStar (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    (τ : DStar m a b) :
    τ.diagram = ILS.augment ((m - first b : ℕ), (m - first b : ℕ))
      (descentD hs hl τ).diagram := rfl

/-- The total count for C*, before restricting the signature. -/
theorem card_CStar (hs : Separated a b) :
    Fintype.card (CStar a b) = ∏ i, (b i + 1 - a i) := by
  rw [Fintype.card_congr (cycleC hs), Fintype.card_pi]
  simp

/-- The D* count in Proposition 10.15's signed-diagram model. -/
theorem card_DStar (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i) :
    Fintype.card (DStar m a b) = ∏ i, (b i + 1 - a i) := by
  rw [Fintype.card_congr (descentD hs hl), card_CStar hs]

/-- The total number of painted cells in C*. -/
def sizeC (a b : Fin n → ℕ) : ℕ := ∑ i, (a i + b i)

theorem CStar.total (τ : CStar a b) : τ.p + τ.q = 2 * sizeC a b := by
  rw [CStar.p, CStar.q, sizeC, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := τ.lo i
  have := τ.hi i
  omega

private theorem pair_sign (E : ILS) (u v d : ℕ) :
    let F : ILS := (u, v) :: (d, d) :: E
    ILS.sign F = (u + E.sign.1 + 2 * d + E.firstColSign.1 + E.firstColSign.2,
      v + E.sign.2 + 2 * d + E.firstColSign.1 + E.firstColSign.2) ∧
    ILS.firstColSign F = (u + (d : ℤ) + E.firstColSign.1,
      v + (d : ℤ) + E.firstColSign.2) := by
  dsimp only
  rw [ILS.sign_cons_nonneg _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _),
    ILS.sign_cons_nonneg _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)]
  simp only [ILS.firstColSign_cons, Int.natAbs_natCast, Prod.mk.injEq]
  omega

private theorem first_le (hl : ∀ i, b i ≤ leftD m a i) : first b ≤ m := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have := hl 0
    simpa [first, leftD] using this

private theorem CStar.diagram_info (hs : Separated a b) (τ : CStar a b) :
    ILS.sign τ.diagram = ((τ.p : ℤ), (τ.q : ℤ)) ∧
    (ILS.firstColSign τ.diagram).2 + τ.p = (first b : ℤ) + sizeC a b ∧
    (ILS.firstColSign τ.diagram).1 + τ.q = (first b : ℤ) + sizeC a b := by
  induction n with
  | zero =>
    simp [CStar.diagram, rowsC, ILS.sign, ILS.firstColSign, first, sizeC, CStar.p, CStar.q]
  | succ n ih =>
    let h := (τ.lo 0).trans (τ.hi 0)
    let σ := (doubleDescent hs h τ).1
    obtain ⟨he, hf, hg⟩ := ih hs.rest σ
    have hu := σ.total
    have hd := first_le hs.left
    have hsum : sizeC a b = a 0 + b 0 + sizeC (drop a) (drop b) := by
      rw [sizeC, Fin.sum_univ_succ]
      rfl
    let u := 2 * (tail τ).val
    let v := 2 * (b 0 - a 0 - (tail τ).val)
    have hp : τ.p = 2 * a 0 + u + σ.p := (doubleDescent_signature hs h τ).1
    have hq : τ.q = 2 * a 0 + v + σ.q := (doubleDescent_signature hs h τ).2
    have huv : u + v = 2 * (b 0 - a 0) := by unfold u v; omega
    obtain ⟨hsig, hcol⟩ := pair_sign σ.diagram u v (a 0 - first (drop b))
    have hrows : τ.diagram = ((u : ℤ), (v : ℤ)) ::
        ((a 0 - first (drop b) : ℕ), (a 0 - first (drop b) : ℕ)) :: σ.diagram := rfl
    rw [hrows, hsig, hcol, he, first]
    simp only [Prod.mk.injEq]
    omega

/-- The actual signed diagram has the PBP signature, using (9.11). -/
theorem CStar.diagram_sign (hs : Separated a b) (τ : CStar a b) :
    ILS.sign τ.diagram = ((τ.p : ℤ), (τ.q : ℤ)) :=
  (τ.diagram_info hs).1

/-- The actual D* diagram has both coordinates equal to its painted size. -/
theorem DStar.diagram_sign (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    (τ : DStar m a b) :
    ILS.sign τ.diagram = ((τ.signature.1 : ℤ), (τ.signature.2 : ℤ)) := by
  let σ := descentD hs hl τ
  obtain ⟨he, hf, hg⟩ := σ.diagram_info hs
  have hm := first_le hl
  rw [augment_DStar hs hl, ILS.augment,
    ILS.sign_cons_nonneg _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _), he]
  change _ = ((↑(m + sizeC a b) : ℤ), (↑(m + sizeC a b) : ℤ))
  simp only [Prod.mk.injEq]
  dsimp only [σ] at hf hg ⊢
  omega

/-- Fixed-signature version of the C* bijection. This is the combinatorial
part of Proposition 10.15. The identification with real orbits uses the
geometric classification and is not assumed here. -/
def signatureEquiv (hs : Separated a b) (p q : ℕ) :
    {τ : CStar a b // τ.p = p ∧ τ.q = q} ≃
    {r : Splits a b // ILS.sign (rowsC a b fun i ↦ (r i).val) = ((p : ℤ), (q : ℤ))} :=
  (cycleC hs).subtypeEquiv fun τ ↦ by
    change _ ↔ ILS.sign τ.diagram = ((p : ℤ), (q : ℤ))
    rw [τ.diagram_sign hs]
    simp

/-- The C* term of (9.31) for δ = 0, computed from target signature and source. -/
def liftC (p q : ℕ) (E : ILS) : ILS :=
  ILS.augment ((p : ℤ) - E.sign.1 - E.firstColSign.2,
    (q : ℤ) - E.sign.2 - E.firstColSign.1) E

/-- The unique D* summand of (9.32) for δ = 0 and columns 2m, 2b₀. -/
def liftD (m : ℕ) (b : Fin n → ℕ) (E : ILS) : ILS :=
  let d := (2 * m - 2 * first b) / 2
  ILS.augment (d, d) E

theorem liftC_diagram {a b : Fin (n + 1) → ℕ} (hs : Separated a b) (τ : CStar a b) :
    liftC τ.p τ.q (descentC hs τ).diagram = τ.diagram := by
  have he := τ.diagram_sign hs
  rw [augment_CStar hs, ILS.augment,
    ILS.sign_cons_nonneg _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _),
    Prod.mk.injEq] at he
  rw [augment_CStar hs, liftC]
  congr 1
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem liftD_diagram (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    (τ : DStar m a b) : liftD m b (descentD hs hl τ).diagram = τ.diagram := by
  rw [augment_DStar hs hl]
  simp only [liftD, show (2 * m - 2 * first b) / 2 = m - first b by omega]

/-- Equation (11.2) evaluated two descents at a time, with the zero list
as initial value. A terminal zero pair is retained in the D* step. -/
def foldC : {n : ℕ} → {a b : Fin n → ℕ} → Separated a b → CStar a b → ILS
  | 0, _, _, _, _ => []
  | _ + 1, a, b, hs, τ =>
    let σ := descentD hs.rest hs.left (descentC hs τ)
    liftC τ.p τ.q (liftD (a 0) (drop b) (foldC hs.rest σ))

/-- A D* chain first descends to the C* chain of the remaining rows. -/
def foldD (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i) (τ : DStar m a b) : ILS :=
  liftD m b (foldC hs (descentD hs hl τ))

/-- The iterated lifts equal the signed row list of the C* correspondence. -/
theorem foldC_eq (hs : Separated a b) (τ : CStar a b) : foldC hs τ = τ.diagram := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldC]
    dsimp only
    rw [ih, liftD_diagram, liftC_diagram]

/-- The iterated lifts equal the signed row list of the D* correspondence. -/
theorem foldD_eq (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    (τ : DStar m a b) : foldD hs hl τ = τ.diagram := by
  rw [foldD, foldC_eq, liftD_diagram]

end Quaternionic
