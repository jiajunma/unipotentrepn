import CombUnipotent.Orbit.Signed

/-!
# Induction of signed diagrams in §9.6

The type of a signed row controls the possible signs, while the complex
Lie algebra controls collapse. The last pair of (9.37), for negative odd
δ₀, is ((-δ₀-1)/2,(-δ₀-1)/2). The pair in Λ stays ((1-δ₀)/2,(1-δ₀)/2).
-/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis (Kind)

variable {s : Kind} {k u t : ℕ} {E : SYD} {a c p : Signs}

def eqPair (j : ℕ) : Signs := (j,j)

/-- All nonnegative splits of t bounded by p, even in each component
for quaternionic families. This discards precisely the zero truncations. -/
def splits (s : Kind) (t : ℕ) (p : Signs) : Finset Signs :=
  ((Finset.range (t+1)).image fun i ↦ (i,t-i)).filter fun a ↦
    a ≤ p ∧ (quaternionic s → bothEven a)

theorem mem_splits :
    c ∈ splits s t p ↔ c.1 + c.2 = t ∧ c ≤ p ∧ (quaternionic s → bothEven c) := by
  simp only [splits, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨i,hi,rfl⟩
    dsimp
    omega
  · intro h
    exact ⟨c.1, by omega, Prod.ext rfl (show t - c.1 = c.2 by omega)⟩

theorem splits_nonempty (hle : t ≤ p.1 + p.2)
    (hq : quaternionic s → t % 2 = 0 ∧ bothEven p) :
    (splits s t p).Nonempty := by
  refine ⟨(min t p.1, t - min t p.1), mem_splits.mpr ?_⟩
  refine ⟨by dsimp; omega, ⟨min_le_right _ _, by dsimp; omega⟩, ?_⟩
  intro he
  obtain ⟨ht, h₁, h₂⟩ := hq he
  simp only [bothEven]
  rcases le_total t p.1 with h|h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

/-- The independent pair is at length two for κ ≥ u and length one
for κ < u. Here u is the number of rows in the inducing diagram. -/
def choices (s : Kind) (k : ℕ) (E : SYD) : Finset Signs :=
  let u := rows E
  if u ≤ k then
    if oddFree s then {eqPair ((k-u)/2)} else splits s (k-u) (eqPair (k-u))
  else
    if oddFree s then splits s (u-k) (hd E) else {eqPair ((u-k)/2)}

/-- The first two output entries and the truncation at length one. -/
structure Change where
  a : Signs
  b : Signs
  r : Signs
  deriving DecidableEq, Repr

def changeRows (s : Kind) (k u : ℕ) (c : Signs) : Change :=
  if u ≤ k then
    ⟨if oddFree s then eqPair ((k-u)%2) else (0,0), c, (0,0)⟩
  else
    ⟨c, if oddFree s then (0,0) else eqPair ((u-k)%2),
      if oddFree s then c else eqPair ((u-k+1)/2)⟩

/-- Calculated from the two component indices in (A.9) and A.7(b). -/
def multiplicity (s : Kind) (k u : ℕ) :=
  if u ≤ k then
    if orthogonal s then 1 + (k-u)%2 else 1
  else
    if orthogonal s then 1 else 1 + (u-k)%2

def Change.apply (z : Change) (E : SYD) : SYD :=
  z.a :: z.b :: (hd E - z.r) :: E.tail

def term (s : Kind) (k : ℕ) (E : SYD) (c : Signs) :=
  (changeRows s k (rows E) c).apply E

/-- A uniform statement of the two parity corrections. -/
def Change.heights (z : Change) (u : ℕ) : Triple :=
  let w := u - (z.r.1 + z.r.2)
  ⟨z.a.1 + z.a.2 + (z.b.1 + z.b.2 + w), z.b.1 + z.b.2 + w, w⟩

structure Permitted (s : Kind) (k : ℕ) (E : SYD) : Prop where
  typed : Typed s E
  positive : 0 < k
  range : rows E.tail ≤ k
  even : quaternionic s → k % 2 = 0

theorem Permitted.parity (h : Permitted s k E) (hq : quaternionic s) :
    k % 2 = 0 ∧ rows E % 2 = 0 := ⟨h.even hq, h.typed.rows_even hq⟩

theorem Permitted.nonempty (h : Permitted s k E) : (choices s k E).Nonempty := by
  have he := rows_split E
  have hr := h.range
  dsimp only [choices]
  split_ifs
  · exact Finset.singleton_nonempty _
  · apply splits_nonempty
    · simp [eqPair]
    · intro hq
      obtain ⟨_,_⟩ := h.parity hq
      simp only [eqPair, bothEven]
      omega
  · rename_i _ ho
    apply splits_nonempty (by omega)
    intro hq
    obtain ⟨_,_⟩ := h.parity hq
    exact ⟨by omega, (ite_eq_left ho : RowOK s (hd E) = _).mp h.typed.head hq⟩
  · exact Finset.singleton_nonempty _

theorem Permitted.weight (h : Permitted s k E) :
    multiplicity s k (rows E) =
    if rows E ≤ k then
      if oddFree s then 1 + (k - rows E)%2 else 1
    else
      if oddFree s then 1 else 1 + (rows E - k)%2 := by
  cases s <;> try rfl
  all_goals
    obtain ⟨_,_⟩ := h.parity rfl
    simp [multiplicity, oddFree, orthogonal]
    split_ifs <;> omega

structure Correct (s : Kind) (k : ℕ) (E : SYD) (z : Change) : Prop where
  fst : RowOK s z.a
  snd : RowOK s.dual z.b
  trunc : RowOK s z.r
  bound : z.r ≤ hd E
  signs : ∀ f ∈ ([Prod.fst, Prod.snd] : List (Signs → ℕ)),
    f z.a + z.b.1 + z.b.2 + rows E = k + z.r.1 + z.r.2 + f z.r
  shape : z.heights (rows E) = collapsed (oddFree s) k (rows E)

theorem Permitted.correct (h : Permitted s k E) (hc : c ∈ choices s k E) :
    Correct s k E (changeRows s k (rows E) c) := by
  have hp := h.positive
  have hr := h.range
  have he := rows_split E
  by_cases hu : rows E ≤ k
  · by_cases ho : oddFree s
    · simp [choices, hu, ho] at hc
      subst c
      simp only [changeRows, ite_eq_left hu, ite_eq_left ho]
      constructor
      · simp [RowOK, ho, bothEven, eqPair]
        intro hq
        obtain ⟨_,_⟩ := h.parity hq
        omega
      · simp [RowOK, ho, eqPair]
      · exact ok_zero _
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · simp [eqPair]; omega
      · simp [eqPair, Change.heights, collapsed, ho, hu]
        split <;> simp <;> omega
    · simp only [choices, ite_eq_left hu, ite_eq_right ho, mem_splits] at hc
      simp only [changeRows, ite_eq_left hu, ite_eq_right ho]
      constructor
      · exact ok_zero _
      · simpa [RowOK, ho] using hc.2.2
      · exact ok_zero _
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · simp; omega
      · simp [Change.heights, collapsed, ho, hu]; omega
  · by_cases ho : oddFree s
    · simp only [choices, ite_eq_right hu, ite_eq_left ho, mem_splits] at hc
      simp only [changeRows, ite_eq_right hu, ite_eq_left ho]
      have ha : RowOK s c := by simpa [RowOK, ho] using hc.2.2
      refine ⟨ha, ok_zero _, ha, hc.2.1, ?_, ?_⟩
      · simp; omega
      · simp [Change.heights, collapsed, ho, hu]; omega
    · simp [choices, hu, ho] at hc
      subst c
      simp only [changeRows, ite_eq_right hu, ite_eq_right ho]
      have hh := h.typed.head
      simp [RowOK, ho] at hh
      constructor
      · simp [RowOK, ho, eqPair]
      · simp [RowOK, ho, eqPair, bothEven]
        intro hq
        obtain ⟨_,_⟩ := h.parity hq
        omega
      · simp [RowOK, ho, eqPair]
      · exact ⟨show (rows E-k+1)/2 ≤ (hd E).1 by omega,
          show (rows E-k+1)/2 ≤ (hd E).2 by omega⟩
      · simp [eqPair]; omega
      · simp [eqPair, Change.heights, collapsed, ho, hu]
        split <;> simp <;> omega

variable {z : Change}

theorem Correct.typed (hz : Correct s k E z) (h : Typed s E) :
    Typed s (z.apply E) := by
  refine ⟨hz.fst,hz.snd, ?_⟩
  rw [dual_dual]
  exact ⟨h.head.sub hz.trunc,h.tail⟩

theorem Correct.signature (hz : Correct s k E z) :
    sig (z.apply E) = sig E + eqPair k := by
  have h₁ := hz.signs Prod.fst (by simp)
  have h₂ := hz.signs Prod.snd (by simp)
  obtain ⟨hp,hq⟩ := hz.bound
  have he := rows_split E
  rw [Change.apply, sig_pair, sig_split E]
  simp only [sig, rows, eqPair, Prod.mk.injEq,
    Prod.fst_sub, Prod.snd_sub, Prod.mk_add_mk]
  omega

theorem Correct.columns (hz : Correct s k E z) :
    cols (z.apply E) = induce (oddFree s) k (cols E) := by
  obtain ⟨hp,hq⟩ := hz.bound
  have he := rows_split E
  rw [induce, first_cols, ← hz.shape]
  simp only [Change.apply, cols, rows, Prod.fst_sub, Prod.snd_sub, Change.heights,
    Triple.cols, tail_cols, List.cons.injEq, and_true]
  omega

theorem Permitted.term_spec (h : Permitted s k E) (hc : c ∈ choices s k E) :
    Typed s (term s k E c) ∧ sig (term s k E c) = sig E + eqPair k ∧
    cols (term s k E c) = induceComplex s k (cols E) := by
  have hz := h.correct hc
  refine ⟨hz.typed h.typed, hz.signature, hz.columns.trans (signed_compatibility s ?_)⟩
  simpa using h.parity

/-- A parameter can be read back from the signed diagram itself. -/
theorem term_value (s : Kind) (k : ℕ) (E : SYD) (c : Signs) :
    value (term s k E c) (if rows E ≤ k then 1 else 0) = c := by
  by_cases h : rows E ≤ k <;> simp [term, Change.apply, changeRows, h]

theorem term_injective (s : Kind) (k : ℕ) (E : SYD) :
    Function.Injective (fun c ↦ value (term s k E c)) := by
  intro a b he
  exact (term_value s k E a).symm.trans
    ((congrFun he _).trans (term_value s k E b))

/-- Negative odd δ₀ is a real case of §9.6, but cannot occur in
(9.37) for an orbit obtained by good descent. -/
theorem no_negative_937 {xs : DualPart} {n : ℕ} (hg : Good s xs n)
    (hs : xs.SortedGE) (ho : oddFree s.dual = false) :
    first (DualPart.momentDescent xs n) ≤ kappa s xs.sum n := by
  have hx := second_le_first hs
  have ht : orthogonal s ∨ quaternionic s := by
    cases s <;> simp [Kind.dual, oddFree, orthogonal, quaternionic] at ho ⊢
  rw [hg.kappa_eq, DualPart.momentDescent, hg.naive ht, Nat.sub_self,
    DualPart.addFirst_zero, first_tail]
  split
  · exact hx
  rename_i hq
  have he := ht.resolve_right hq
  rw [ite_eq_left he]
  have := hg.ortho hq he
  omega

theorem permitted_of_good {xs : DualPart} {n : ℕ} (hg : Good s xs n)
    (hs : xs.SortedGE) (hn : 2 ≤ xs.sum)
    (ht : Typed s.dual E) (he : cols E = DualPart.momentDescent xs n)
    (hq : quaternionic s → xs.sum % 2 = 0 ∧ n % 2 = 0) :
    Permitted s.dual (kappa s xs.sum n) E := by
  refine ⟨ht, hg.kappa_pos hs hn, ?_, ?_⟩
  · rw [← second_cols, he]; exact hg.kappa_ge hs
  · rw [quaternionic_dual]
    exact fun h ↦ kappa_even h (hq h).1 (hq h).2

/-- The old last entry gives the wrong total number of boxes. This is
the zero orbit in sp₂, with κ=1. The corrected term has two length-two rows. -/
theorem negative_odd_example :
    let E : SYD := [(1,1)]
    let old := (Change.mk (1,1) (1,1) (1,1)).apply E
    let new := term .C 1 E (0,0)
    Permitted .C 1 E ∧ choices .C 1 E = {(0,0)} ∧ multiplicity .C 1 2 = 2 ∧
    sig old = (3,3) ∧ sig new = (2,2) ∧ sig new = sig E + eqPair 1 ∧
    cols old = [4,2,0] ∧ cols new = [2,2,0] ∧
    cols new = induceComplex .C 1 (cols E) := by
  refine ⟨⟨?_,by decide,by decide,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · simp [Typed, RowOK, oddFree]
  · simp [quaternionic]

end BMSZ.Orbit.SYD
