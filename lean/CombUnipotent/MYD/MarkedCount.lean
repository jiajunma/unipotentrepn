import CombUnipotent.MYD.FixedForm
import CombUnipotent.CountingProof.Polynomial

/-! # Counting marked diagrams directly from their columns

Every row length contributes a finite list of allowed marked multiplicities.
The reference enumeration keeps the order of row lengths, including empty
groups. The polynomial algorithm multiplies their signature distributions
without constructing the list of diagrams. Neither algorithm uses paintings.
-/

namespace BMSZ.MarkedCount
open DualPart Orbit Orbit.SYD

variable {γ : RootType} {xs : DualPart} {a : ℤ × ℤ} {E : ILS} {x y m : ℕ}

/-- All integers of absolute value m. Zero has a single marking. -/
def marks (m : ℕ) : List ℤ := if m = 0 then [0] else [m, -(m : ℤ)]

theorem mem_marks {p : ℤ} : p ∈ marks m ↔ p.natAbs = m := by
  unfold marks
  split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

theorem nodup_marks (m : ℕ) : (marks m).Nodup := by
  unfold marks
  split <;> simp
  omega

/-- At an unrestricted row length, split the multiplicity and then mark each part. -/
def freePairs (m : ℕ) : ILS :=
  (List.range (m + 1)).flatMap fun k ↦ marks k ×ˢ marks (m - k)

theorem mem_freePairs : a ∈ freePairs m ↔ a.1.natAbs + a.2.natAbs = m := by
  rcases a with ⟨p, q⟩
  simp only [freePairs, List.mem_flatMap, List.mem_range, List.mem_product, mem_marks]
  constructor
  · rintro ⟨k, hk, hp, hq⟩
    omega
  · intro h
    exact ⟨p.natAbs, by omega, rfl, by omega⟩

theorem nodup_freePairs (m : ℕ) : (freePairs m).Nodup := by
  rw [freePairs, List.nodup_flatMap]
  refine ⟨fun _ _ ↦ (nodup_marks _).product (nodup_marks _), ?_⟩
  apply (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
  intro i j hij
  apply List.disjoint_left.mpr
  intro a hi hj
  exact hij ((mem_marks.mp (List.mem_product.mp hi).1).symm.trans
    (mem_marks.mp (List.mem_product.mp hj).1))

theorem length_freePairs (m : ℕ) : (freePairs m).length = if m = 0 then 1 else 4 * m := by
  have he : (freePairs m).toFinset = SignTargetFinset m := by
    ext a
    rw [List.mem_toFinset, mem_freePairs, mem_SignTargetFinset]
  rw [← List.toFinset_card_of_nodup (nodup_freePairs m), he, SignTargetFinset_card]

/-- Consecutive column heights x,y determine x-y rows of the current length.
On constrained lengths the only possibility is an equal nonnegative pair. -/
def rowPairs (γ : RootType) (x y : ℕ) : ILS :=
  if y ≤ x then
    if γ = .C ∨ γ = .M then
      let t : ℤ := ((x - y) / 2 : ℕ)
      if (x - y) % 2 = 0 then [(t, t)] else []
    else freePairs (x - y)
  else []

theorem mem_rowPairs :
    a ∈ rowPairs γ x y ↔ a.1.natAbs + a.2.natAbs + y = x ∧
      (γ = .C ∨ γ = .M → a.1 = a.2 ∧ 0 ≤ a.1) := by
  rcases a with ⟨p, q⟩
  unfold rowPairs
  split
  · split
    · next h =>
      simp only [h, true_implies]
      split
      · simp only [List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          simp only [Int.natAbs_natCast]
          exact ⟨by omega, trivial, Int.natCast_nonneg _⟩
        · rintro ⟨hm, rfl, hp⟩
          omega
      · exact iff_of_false List.not_mem_nil (by rintro ⟨hm, rfl, hp⟩; omega)
    · next h => simp only [h, false_implies, and_true, mem_freePairs]; omega
  · exact iff_of_false List.not_mem_nil (fun h ↦ by have := h.1; omega)

theorem nodup_rowPairs (γ : RootType) (x y : ℕ) : (rowPairs γ x y).Nodup := by
  unfold rowPairs
  split_ifs <;> simp [nodup_freePairs]

theorem valid_cons : ILS.ValidFor (a :: E) γ ↔
    (γ = .C ∨ γ = .M → a.1 = a.2 ∧ 0 ≤ a.1) ∧ E.ValidFor γ.dualDescent := by
  constructor
  · intro h
    refine ⟨?_, h.tail (.inl rfl)⟩
    rintro (rfl | rfl) <;> exact h 0 (Nat.succ_pos _) rfl
  · rintro ⟨ha, ht⟩
    cases γ <;> first
      | exact ILS.IsSymplectic.augment ht a
      | exact ILS.IsOrthogonal.augment ht (ha (by simp)).1 (ha (by simp)).2

/-- Independent rows, with the parity constraint changing at each column. -/
def diagrams : RootType → DualPart → List ILS
  | _, [] => [[]]
  | γ, x :: xs =>
    let tail := diagrams γ.dualDescent xs
    (rowPairs γ x (first xs)).flatMap fun a ↦ tail.map (a :: ·)

theorem mem_diagrams :
    E ∈ diagrams γ xs ↔ E.ValidFor γ ∧ cols E.unmark = xs := by
  induction xs generalizing E γ with
  | nil =>
    cases E with
    | nil =>
      exact iff_of_true List.mem_cons_self ⟨by cases γ <;> intro i hi <;> simp at hi, rfl⟩
    | cons a E => simp [diagrams, cols]
  | cons x xs ih =>
    rw [diagrams, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨E, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨hv, hc⟩ := ih.mp he
      obtain ⟨hm, ht⟩ := mem_rowPairs.mp ha
      rw [← hc, first_cols] at hm
      exact ⟨valid_cons.mpr ⟨ht, hv⟩, congrArg₂ List.cons hm hc⟩
    · rintro ⟨hv, hc⟩
      cases E with
      | nil => contradiction
      | cons a E =>
        obtain ⟨ht, hv⟩ := valid_cons.mp hv
        rw [unmark_cons, cols, rows, List.cons.injEq] at hc
        refine ⟨a, mem_rowPairs.mpr ⟨?_, ht⟩,
          List.mem_map.mpr ⟨E, ih.mpr ⟨hv, hc.2⟩, rfl⟩⟩
        rw [← hc.2, first_cols]
        exact hc.1

theorem nodup_diagrams (γ : RootType) (xs : DualPart) : (diagrams γ xs).Nodup := by
  induction xs generalizing γ with
  | nil => simp [diagrams]
  | cons x xs ih =>
    rw [diagrams, List.nodup_flatMap]
    refine ⟨fun _ _ ↦ (ih _).map (by simp [Function.Injective]), ?_⟩
    apply (List.nodup_iff_pairwise_ne.mp (nodup_rowPairs _ _ _)).imp
    intro a b hab
    apply List.disjoint_left.mpr
    rintro _ h k
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨_, _, he⟩ := List.mem_map.mp k
    exact hab (List.cons.inj he).1.symm

private theorem cols_length (E : ILS) : (cols E.unmark).length = E.length := by
  induction E with
  | nil => rfl
  | cons a E ih => rw [unmark_cons, cols, List.length_cons, List.length_cons, ih]

theorem mem_bv {dp : DualPart} :
    E ∈ diagrams γ (bvCols dp γ) ↔ IsDiagram dp γ E := by
  rw [mem_diagrams]
  constructor
  · rintro ⟨hv, hc⟩
    exact ⟨hv, fun i ↦ by rw [hc], (cols_length E).symm.trans (congrArg List.length hc)⟩
  · intro he
    refine ⟨he.valid, List.ext_getElem ((cols_length E).trans he.width) ?_⟩
    intro i hi hj
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using he.shape i

/-- Marked basis elements at an arbitrary prescribed column list and signature. -/
def Fibre (γ : RootType) (xs : DualPart) (z : Signs) : Set ILS.MarkedCycle :=
  {L | ∃ E : ILS, E.ValidFor γ ∧ cols E.unmark = xs ∧ E.sign = intPair z ∧
    ACResult.realize [(1, E)] = L}

theorem fibre_bv (dp : DualPart) (γ : RootType) (z : Signs) :
    Fibre γ (bvCols dp γ) z = DiagramFibre dp γ z := by
  ext L
  have he (E : ILS) : IsDiagram dp γ E ↔ E.ValidFor γ ∧ cols E.unmark = bvCols dp γ :=
    mem_bv.symm.trans mem_diagrams
  simp only [Fibre, DiagramFibre, Set.mem_ofPred_eq, he, and_assoc]

/-- Reference enumeration at an ordered signature, without repeated lists. -/
def fixed (γ : RootType) (xs : DualPart) (z : Signs) :=
  (diagrams γ xs).filter fun E ↦ sig E.unmark == z

theorem mem_fixed {z : Signs} :
    E ∈ fixed γ xs z ↔ E.ValidFor γ ∧ cols E.unmark = xs ∧ E.sign = intPair z := by
  simp [fixed, mem_diagrams, unmark_sig, intPair, Prod.ext_iff, and_assoc]

theorem nodup_fixed (γ : RootType) (xs : DualPart) (z : Signs) :
    (fixed γ xs z).Nodup :=
  (nodup_diagrams γ xs).filter _

theorem fixed_bijOn (γ : RootType) (xs : DualPart) (z : Signs) :
    Set.BijOn (fun E ↦ ACResult.realize [(1, E)]) (↑(fixed γ xs z).toFinset : Set ILS)
      (Fibre γ xs z) := by
  have hf (E : ILS) : E ∈ (fixed γ xs z).toFinset ↔
      E.ValidFor γ ∧ cols E.unmark = xs ∧ E.sign = intPair z :=
    List.mem_toFinset.trans mem_fixed
  constructor
  · intro E he
    obtain ⟨hv, hc, hs⟩ := (hf E).mp he
    exact ⟨E, hv, hc, hs, rfl⟩
  constructor
  · intro E he F hf' hab
    have hl : cols E.unmark = cols F.unmark :=
      ((hf E).mp he).2.1.trans ((hf F).mp hf').2.1.symm
    apply ACResult.singleton_eq _ hab
    rw [← cols_length E, ← cols_length F, hl]
  · rintro _ ⟨E, hv, hc, hs, rfl⟩
    exact ⟨E, (hf E).mpr ⟨hv, hc, hs⟩, rfl⟩

theorem fibre_finite (γ : RootType) (xs : DualPart) (z : Signs) : (Fibre γ xs z).Finite :=
  (fixed_bijOn γ xs z).finite_iff_finite.mp (Finset.finite_toSet _)

theorem fixed_card (γ : RootType) (xs : DualPart) (z : Signs) :
    (fixed γ xs z).length = Nat.card (Fibre γ xs z) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (fixed_bijOn γ xs z).bijective)]
  change _ = Nat.card ↥(fixed γ xs z).toFinset
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup (nodup_fixed _ _ _)]

open SignatureCounts SignatureCounts.Dense

/-- The two exponents of the contribution in (9.11) for length i+1. -/
def weight (i : ℕ) (a : ℤ × ℤ) : Signs :=
  ((ILS.signRow i a).1.toNat, (ILS.signRow i a).2.toNat)

theorem int_weight (i : ℕ) (a : ℤ × ℤ) : intPair (weight i a) = ILS.signRow i a := by
  have hh : (0 : ℤ) ≤ (i + 1 : ℤ) / 2 := by omega
  have hr : (0 : ℤ) ≤ (i + 1 : ℤ) % 2 := by omega
  apply Prod.ext <;> simp only [intPair, weight, ILS.signRow] <;>
    apply Int.toNat_of_nonneg <;> positivity

/-- The index i keeps track of the original row length after dropping columns. -/
def total : ℕ → ILS → Signs
  | _, [] => (0, 0)
  | i, a :: E =>
    let p := weight i a
    let q := total (i + 1) E
    (p.1 + q.1, p.2 + q.2)

theorem int_total (i : ℕ) (E : ILS) : intPair (total i E) = E.signAux i := by
  induction E generalizing i with
  | nil => rfl
  | cons a E ih =>
    rw [total, ILS.signAux, ← int_weight, ← ih]
    simp [intPair]

theorem total_zero (E : ILS) : total 0 E = sig E.unmark := by
  have h := int_total 0 E
  rw [← ILS.sign_eq_signAux, unmark_sig] at h
  simpa [intPair, Prod.ext_iff] using h

/-- One polynomial multiplication per row length, with the higher lengths shared
by all choices of the next pair. The coefficient index is the positive dimension. -/
def dense : RootType → DualPart → ℕ → Poly
  | _, [], _ => [1]
  | γ, x :: xs, i =>
    times 0 ((rowPairs γ x (first xs)).map (weight i)) (dense γ.dualDescent xs (i + 1))

theorem dense_spec (γ : RootType) (xs : DualPart) (i : ℕ) :
    Represents (dense γ xs i) ((diagrams γ xs).map (total i)) := by
  induction xs generalizing γ i with
  | nil => exact one
  | cons x xs ih =>
    have hm := (ih γ.dualDescent (i + 1)).mul 0 ((rowPairs γ x (first xs)).map (weight i))
    rw [dense]
    simpa only [diagrams, product, shift, List.flatMap_map, List.map_flatMap, List.map_map,
      Function.comp_def, zero_add, total] using hm

/-- Count at a prescribed signature for an arbitrary list of column heights. -/
def forColumns (γ : RootType) (xs : DualPart) (z : Signs) : ℕ :=
  if z.1 + z.2 = xs.sum then (dense γ xs 0).getD z.1 0 else 0

theorem forColumns_eq_length (γ : RootType) (xs : DualPart) (z : Signs) :
    forColumns γ xs z = (fixed γ xs z).length := by
  have hd (u : Signs) (hu : u ∈ (diagrams γ xs).map (total 0)) : u.1 + u.2 = xs.sum := by
    obtain ⟨E, he, rfl⟩ := List.mem_map.mp hu
    rw [total_zero, sig_total, (mem_diagrams.mp he).2]
  rw [forColumns, ← (dense_spec γ xs 0).at_signature hd z, coeff,
    List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  simp only [Function.comp_def, total_zero, fixed]

theorem forColumns_spec (γ : RootType) (xs : DualPart) (z : Signs) :
    forColumns γ xs z = Nat.card (Fibre γ xs z) :=
  (forColumns_eq_length γ xs z).trans (fixed_card γ xs z)

/-- Independent count of the target of Proposition 4.11, also outside its hypotheses. -/
def count (dp : DualPart) (γ : RootType) (z : Signs) : ℕ :=
  forColumns γ (bvCols dp γ) z

theorem count_spec (dp : DualPart) (γ : RootType) (z : Signs) :
    count dp γ z = Nat.card (DiagramFibre dp γ z) := by
  rw [count, forColumns_spec, fibre_bv]

end BMSZ.MarkedCount
