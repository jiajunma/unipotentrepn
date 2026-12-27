import CombUnipotent.MYD.MarkedProduct

/-! # Forgetting the marks over a prescribed signed diagram

The exponent is the number of positive coordinates at unrestricted row
lengths. In particular a zero multiplicity has no choice of character.
-/

namespace BMSZ.MarkedCount
open DualPart Orbit Orbit.SYD

variable {γ : RootType} {xs : DualPart} {a z : Signs} {p : ℤ × ℤ} {E D : SYD} {X : ILS}
  {x y : ℕ}

private def prepend {α : Type} : α × List α ↪ List α where
  toFun t := t.1 :: t.2
  inj' := by
    rintro ⟨a, E⟩ ⟨b, D⟩ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

private theorem mem_prepend {α : Type} {a : α} {E : List α} (u : Finset α) (v : Finset (List α)) :
    a :: E ∈ (u ×ˢ v).map prepend ↔ a ∈ u ∧ E ∈ v := by
  change prepend (a, E) ∈ (u ×ˢ v).map prepend ↔ _
  rw [Finset.mem_map', Finset.mem_product]

private theorem nil_prepend {α : Type} (u : Finset α) (v : Finset (List α)) :
    [] ∉ (u ×ˢ v).map prepend := by
  simp [Finset.mem_map, prepend]

theorem ordinary_row : RowOK (ordinary γ) a ↔ (γ = .C ∨ γ = .M → a.1 = a.2) := by
  cases γ <;> simp [ordinary, RowOK, oddFree, quaternionic]

/-- Enumerate only nonnegative splits of x-y, with no character attached. -/
def signedPairs (γ : RootType) (x y : ℕ) : Finset Signs :=
  ((Finset.range (x + 1)).image fun k ↦ (k, x - y - k)).filter fun a ↦
    a.1 + a.2 + y = x ∧ (γ = .C ∨ γ = .M → a.1 = a.2)

theorem mem_signedPairs :
    a ∈ signedPairs γ x y ↔ a.1 + a.2 + y = x ∧ RowOK (ordinary γ) a := by
  rw [signedPairs, Finset.mem_filter, ordinary_row]
  refine and_iff_right_of_imp fun h ↦ Finset.mem_image.mpr ⟨a.1, ?_, ?_⟩
  · exact Finset.mem_range.mpr (by omega)
  · exact Prod.ext rfl (by dsimp; omega)

/-- Signed diagrams without marks, constructed directly from their column heights. -/
def signedDiagrams : RootType → DualPart → Finset SYD
  | _, [] => {[]}
  | γ, x :: xs =>
    (signedPairs γ x (first xs) ×ˢ signedDiagrams γ.dualDescent xs).map prepend

theorem mem_signedDiagrams :
    E ∈ signedDiagrams γ xs ↔ Typed (ordinary γ) E ∧ cols E = xs := by
  induction xs generalizing E γ with
  | nil => cases E <;> simp [signedDiagrams, Typed, cols]
  | cons x xs ih =>
    rw [signedDiagrams]
    cases E with
    | nil => exact iff_of_false (nil_prepend _ _) (by simp [cols])
    | cons a E =>
      rw [mem_prepend, mem_signedPairs, ih, ordinary_dual, Typed, cols, rows, List.cons.injEq]
      constructor
      · rintro ⟨⟨hm, ha⟩, hv, hc⟩
        rw [← hc, first_cols] at hm
        exact ⟨⟨ha, hv⟩, hm, hc⟩
      · rintro ⟨⟨ha, hv⟩, hm, hc⟩
        rw [← hc, first_cols]
        exact ⟨⟨hm, ha⟩, hv, rfl⟩

def signedAt (γ : RootType) (xs : DualPart) (z : Signs) : Finset SYD :=
  (signedDiagrams γ xs).filter fun E ↦ sig E = z

theorem mem_signedAt :
    E ∈ signedAt γ xs z ↔ Typed (ordinary γ) E ∧ cols E = xs ∧ sig E = z := by
  rw [signedAt, Finset.mem_filter, mem_signedDiagrams, and_assoc]

/-- All markings of one prescribed pair. -/
def markOptions (γ : RootType) (a : Signs) : Finset (ℤ × ℤ) :=
  if γ = .C ∨ γ = .M then (if a.1 = a.2 then {intPair a} else ∅)
  else (marks a.1).toFinset ×ˢ (marks a.2).toFinset

theorem mem_markOptions : p ∈ markOptions γ a ↔ absPair p = a ∧
    (γ = .C ∨ γ = .M → p.1 = p.2 ∧ 0 ≤ p.1) := by
  rcases a with ⟨r, s⟩
  rcases p with ⟨u, v⟩
  unfold markOptions
  split
  · next h =>
    simp only [h, true_implies, intPair, absPair, Prod.mk.injEq]
    split
    · rw [Finset.mem_singleton, Prod.mk.injEq]
      omega
    · exact iff_of_false (Finset.notMem_empty _) (by rintro ⟨⟨hu, hv⟩, rfl, _⟩; omega)
  · next h => simp [h, mem_marks, absPair]

/-- Every positive entry of an unrestricted pair contributes one bit. -/
def rowBits (fixed : Bool) (a : Signs) :=
  if fixed then 0 else (if a.1 = 0 then 0 else 1) + (if a.2 = 0 then 0 else 1)

theorem length_marks (m : ℕ) : (marks m).length = 2 ^ (if m = 0 then 0 else 1 : ℕ) := by
  unfold marks
  split <;> rfl

theorem card_markOptions (h : RowOK (ordinary γ) a) :
    (markOptions γ a).card = 2 ^ rowBits (constrained γ 0) a := by
  rw [ordinary_row] at h
  unfold markOptions
  split
  · next hc =>
    have ht : constrained γ 0 = true := by simp [constrained, hc]
    simp [rowBits, ht, h hc]
  · next hc =>
    have ht : constrained γ 0 = false := by simp [constrained, hc]
    rw [Finset.card_product, List.toFinset_card_of_nodup (nodup_marks _),
      List.toFinset_card_of_nodup (nodup_marks _), length_marks, length_marks]
    simp [rowBits, ht, pow_add]

def bits (γ : RootType) (E : SYD) : ℕ :=
  ∑ i ∈ Finset.range E.length, rowBits (constrained γ i) (value E i)

theorem bits_cons (γ : RootType) (a : Signs) (E : SYD) :
    bits γ (a :: E) = rowBits (constrained γ 0) a + bits γ.dualDescent E := by
  rw [bits, List.length_cons, Finset.sum_range_succ', add_comm]
  simp [bits, constrained_succ]

/-- Enumerate the fibre of the forgetful map to signed diagrams. -/
def markings : RootType → SYD → Finset ILS
  | _, [] => {[]}
  | γ, a :: E => (markOptions γ a ×ˢ markings γ.dualDescent E).map prepend

theorem mem_markings : X ∈ markings γ E ↔ X.ValidFor γ ∧ X.unmark = E := by
  induction E generalizing X γ with
  | nil =>
    cases X with
    | nil =>
      exact iff_of_true (Finset.mem_singleton_self _) ⟨by cases γ <;> intro i hi <;> simp at hi, rfl⟩
    | cons a X => simp [markings]
  | cons a E ih =>
    rw [markings]
    cases X with
    | nil => exact iff_of_false (nil_prepend _ _) (by simp [ILS.unmark])
    | cons p X =>
      rw [mem_prepend, mem_markOptions, ih, valid_cons, unmark_cons, List.cons.injEq]
      tauto

theorem card_markings (ht : Typed (ordinary γ) E) : (markings γ E).card = 2 ^ bits γ E := by
  induction E generalizing γ with
  | nil => simp [bits, markings]
  | cons a E ih =>
    rw [markings, Finset.card_map, Finset.card_product, card_markOptions ht.1,
      ih (by rw [ordinary_dual]; exact ht.2), bits_cons, pow_add]

theorem unmark_mem (h : X ∈ fixed γ xs z) : X.unmark ∈ signedAt γ xs z := by
  obtain ⟨hv, hc, hs⟩ := mem_fixed.mp h
  refine mem_signedAt.mpr ⟨unmark_typed hv, hc, ?_⟩
  rw [unmark_sig] at hs
  simpa [intPair, Prod.ext_iff] using hs

theorem markings_eq (h : E ∈ signedAt γ xs z) :
    ((fixed γ xs z).toFinset.filter fun X ↦ X.unmark = E) = markings γ E := by
  obtain ⟨_, hc, hs⟩ := mem_signedAt.mp h
  ext X
  rw [Finset.mem_filter, List.mem_toFinset, mem_fixed, mem_markings]
  constructor
  · exact fun ⟨⟨hv, _, _⟩, he⟩ ↦ ⟨hv, he⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨⟨hv, hc, by rw [unmark_sig, hs]; rfl⟩, rfl⟩

/-- The fixed-signature count is the sum of the products over the signed diagrams. -/
theorem weighted_sum (γ : RootType) (xs : DualPart) (z : Signs) :
    forColumns γ xs z = ∑ E ∈ signedAt γ xs z, 2 ^ bits γ E := by
  have hm : Set.MapsTo ILS.unmark (↑(fixed γ xs z).toFinset : Set ILS) ↑(signedAt γ xs z) :=
    fun _ h ↦ unmark_mem (List.mem_toFinset.mp h)
  rw [forColumns_eq_length, ← List.toFinset_card_of_nodup (nodup_fixed _ _ _),
    Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro E he
  rw [markings_eq he, card_markings (mem_signedAt.mp he).1]

/-- A cycle contains a term with underlying signed row function E. -/
def HasSigned (L : ILS.MarkedCycle) (E : SYD) :=
  ∃ v ∈ L.support, ILS.MarkedPoint.forget v = value E

theorem hasSigned_single :
    HasSigned (ACResult.realize [(1, X)]) E ↔ value X.unmark = value E := by
  simp [HasSigned, ACResult.realize, ILS.forget_marked]
  rfl

/-- The fibre over one signed diagram within the integral cycles at a fixed real form. -/
def Above (γ : RootType) (xs : DualPart) (z : Signs) (E : SYD) : Set ILS.MarkedCycle :=
  {L | L ∈ Fibre γ xs z ∧ HasSigned L E}

theorem eq_of_value (hc : cols D = cols E) (he : value D = value E) : D = E := by
  have hl (F : SYD) : (cols F).length = F.length := by induction F <;> simp_all [cols]
  apply List.ext_getElem (by rw [← hl D, ← hl E, hc])
  intro i hi hj
  simpa only [value, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] using congrFun he i

/-- All choices lead to distinct basis elements over the given unmarked point. -/
theorem markings_bijOn (h : E ∈ signedAt γ xs z) :
    Set.BijOn (fun X ↦ ACResult.realize [(1, X)]) (↑(markings γ E) : Set ILS) (Above γ xs z E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hx
    have he := (mem_markings.mp hx).2
    have hm : X ∈ (fixed γ xs z).toFinset :=
      (Finset.mem_filter.mp (show X ∈ _ from (markings_eq h).symm ▸ hx)).1
    exact ⟨(fixed_bijOn γ xs z).mapsTo hm, hasSigned_single.mpr (congrArg value he)⟩
  · intro X hx Y hy he
    have hu := (mem_markings.mp hx).2.trans (mem_markings.mp hy).2.symm
    exact ACResult.singleton_eq (by simpa [ILS.unmark] using congrArg List.length hu) he
  · rintro _ ⟨⟨X, hv, hc, _, rfl⟩, he⟩
    have hu := eq_of_value (hc.trans (mem_signedAt.mp h).2.1.symm) (hasSigned_single.mp he)
    exact ⟨X, mem_markings.mpr ⟨hv, hu⟩, rfl⟩

theorem card_above (h : E ∈ signedAt γ xs z) :
    Nat.card (Above γ xs z E) = 2 ^ bits γ E := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (markings_bijOn h).bijective)]
  change Nat.card ↥(markings γ E) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_markings (mem_signedAt.mp h).1]

end BMSZ.MarkedCount
