import CombUnipotent.CountingProof.LegacyDictionaryList
import CombUnipotent.CountingProof.LegacySpecialOutput
import CombUnipotent.CountingProof.LegacyFirstChoice

/-!
# Two different uses of the two dpart2drc functions

The Python spelling B uses a single copy of the untagged words, represented by Bplus.
All comparisons take place after dropping empty words. The direct entry point is partial
at empty D. The table entry point handles the same input using its padded row list.
-/

noncomputable section

namespace BMSZ.Counting.LegacyComparison

open DualPart DualPart.Counting.LegacyDictionary SignatureCounts
open LegacyFill
open LegacyTwist (packed tuple)
open LegacyShapes (choices ppidx ppidx_eq ppidx_nodup mem_choices)
open LegacySpecial (drcs drcs_eq selected selected_length selected_nodup)

variable {dp : DualPart} {γ : RootType} {w : PPSet} {L : List DRC}

/-- The column filters in both definitions of reg_drc. -/
def normalize (d : DRC) : DRC :=
  (d.1.filter (fun t ↦ 0 < t.length), d.2.filter (fun t ↦ 0 < t.length))

private theorem filter_tuple (D : PaintedYoungDiagram) :
    (tuple D).filter (fun t ↦ 0 < t.length) = tuple D := by
  apply List.filter_eq_self.mpr
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  rw [decide_eq_true_eq, LegacyTwist.column_length, ← YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.mem_iff_lt_rowLen]
  exact List.mem_range.mp hj

theorem normalize_packed (t : PBP) : normalize (packed t) = packed t := by
  rw [LegacyTwist.packed_tuple]
  exact Prod.ext (filter_tuple t.P) (filter_tuple t.Q)

theorem normalize_padding (d : DRC) (m n : ℕ) :
    normalize (d.1 ++ List.replicate m [], d.2 ++ List.replicate n []) = normalize d := by
  have he (k : ℕ) : (List.replicate k ([] : LegacyTwist.Word)).filter
      (fun t ↦ 0 < t.length) = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp only [normalize, List.filter_append, he, List.append_nil]

theorem normalize_list (l : List PBP) : (l.map packed).map normalize = l.map packed := by
  simp [List.map_map, Function.comp_def, normalize_packed]

theorem normalize_selected (dp : DualPart) (γ : RootType) (w : PPSet) :
    (selected dp γ w).map normalize = selected dp γ w :=
  normalize_list _

private theorem bd_positive {b : Bool} (h : OrbitInput dp (bdLabel b)) :
    0 < countPBP dp (bdLabel b) := by
  have hp : 0 < (bdList dp b ∅).length := by
    rw [bd_total h]
    by_cases hn : dp = []
    · subst dp
      cases b <;> decide
    have hd : 0 < (recurse b dp).d.length := recurse_tail_positive h hn .DD
    simp only [Triple.all, List.length_append]
    omega
  cases b
  · change 0 < (atSelection dp .D ∅).length at hp
    rw [countPBP_exact (γ := .D) h (by simp [selections])] at hp
    exact hp
  · have h' : OrbitInput dp .Bminus := h.of_ordinary rfl
    change 0 < (atSelection dp .Bplus ∅ ++ atSelection dp .Bminus ∅).length at hp
    rw [List.length_append, countPBP_exact (γ := .Bplus) h (by simp [selections]),
      countPBP_exact h' (by simp [selections])] at hp
    change 0 < countPBP dp .Bplus + countPBP dp .Bplus at hp
    change 0 < countPBP dp .Bplus
    omega

/-- Every legal input gives at least one untagged special painting. -/
theorem count_positive (h : OrbitInput dp γ) : 0 < countPBP dp γ := by
  cases γ with
  | C => exact Legacy.one_selection_pos (b := false) h
  | M => exact Legacy.one_selection_pos (b := true) h
  | D => exact bd_positive (b := false) h
  | Bplus => exact bd_positive (b := true) h
  | Bminus => exact bd_positive (b := true) (h.of_ordinary rfl)

/-- Normalized package output, with all choices ordered by cardinality. -/
def reference (dp : DualPart) (γ : RootType) : List DRC :=
  (bySize dp γ).map packed

/-- The order produced by the table in build_pbp_bijection. -/
def rows (dp : DualPart) (γ : RootType) : List (PPSet × List DRC) :=
  (choices dp γ).map fun w ↦ (w, selected dp γ w)

theorem mem_rows (h : OrbitInput dp γ) :
    (w,L) ∈ rows dp γ ↔ w ∈ selections dp γ ∧ L = selected dp γ w := by
  simp [rows, mem_choices h.parity, eq_comm]

theorem rows_nodup (dp : DualPart) (γ : RootType) : ((rows dp γ).map Prod.fst).Nodup := by
  simpa [rows, Function.comp_def, LegacyShapes.choices] using
    LegacyShapes.masks_nodup (ppidx_nodup dp γ)

theorem rows_flat (h : OrbitInput dp γ) :
    (rows dp γ).flatMap Prod.snd = (graph h).map Prod.fst := by
  rw [keys_eq, rows, List.flatMap_map, byMask, List.map_flatMap]
  rfl

theorem reference_perm (h : OrbitInput dp γ) :
    (reference dp γ).Perm ((graph h).map Prod.fst) := by
  rw [keys_eq]
  exact ((bySize_perm h.parity).trans (byMask_perm h.parity).symm).map packed

theorem reference_nodup (h : OrbitInput dp γ) : (reference dp γ).Nodup :=
  (reference_perm h).nodup_iff.mpr (keys_nodup h)

theorem reference_eq_keys (h : OrbitInput dp γ) :
    (reference dp γ).toFinset = ((graph h).map Prod.fst).toFinset := by
  ext d
  simp only [List.mem_toFinset, (reference_perm h).mem_iff]

theorem reference_card (h : OrbitInput dp γ) :
    (reference dp γ).toFinset.card = countPBP dp γ * 2 ^ (primitivePairs dp γ).card := by
  rw [List.toFinset_card_of_nodup (reference_nodup h), reference, List.length_map, total_size h]

theorem mem_reference (h : OrbitInput dp γ) (d : DRC) :
    d ∈ reference dp γ ↔ ∃ w ∈ selections dp γ, d ∈ selected dp γ w := by
  rw [(reference_perm h).mem_iff, ← rows_flat h, List.mem_flatMap]
  constructor
  · rintro ⟨⟨w,L⟩,hw,hd⟩
    obtain ⟨hm,rfl⟩ := (mem_rows h).mp hw
    exact ⟨w,hm,hd⟩
  · rintro ⟨w,hw,hd⟩
    exact ⟨(w,_),(mem_rows h).mpr ⟨hw,rfl⟩,hd⟩

private theorem empty_mem (dp : DualPart) (γ : RootType) : ∅ ∈ selections dp γ :=
  Finset.mem_powerset.mpr (Finset.empty_subset _)

theorem special_subset (h : OrbitInput dp γ) :
    (selected dp γ ∅).toFinset ⊆ (reference dp γ).toFinset := by
  intro d hd
  exact List.mem_toFinset.mpr ((mem_reference h d).mpr ⟨∅,empty_mem ..,List.mem_toFinset.mp hd⟩)

theorem selection_unique {v : PPSet} {d : DRC}
    (hw : w ∈ selections dp γ) (hv : v ∈ selections dp γ)
    (hd : d ∈ selected dp γ w) (hd' : d ∈ selected dp γ v) : w = v := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hd'
  obtain ⟨hs,hs',_⟩ := (mem_fill _).mp hs
  obtain ⟨ht,ht',_⟩ := (mem_fill _).mp ht
  have hts := (LegacyTwist.packed_eq_iff_of_label (ht.trans hs.symm)).mp he
  exact Weyl.detects hw hv (hs'.symm.trans ((congrArg (fun a : PBP ↦ a.P.shape) hts.symm).trans
    ht'))

theorem mem_missing (h : OrbitInput dp γ) (d : DRC) :
    d ∈ (reference dp γ).toFinset \ (selected dp γ ∅).toFinset ↔
      ∃ w ∈ selections dp γ, w ≠ ∅ ∧ d ∈ selected dp γ w := by
  rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset, mem_reference h]
  constructor
  · rintro ⟨⟨w,hw,hd⟩,hn⟩
    exact ⟨w,hw,fun he ↦ hn (he ▸ hd),hd⟩
  · rintro ⟨w,hw,hn,hd⟩
    exact ⟨⟨w,hw,hd⟩,fun he ↦ hn (selection_unique hw (empty_mem ..) hd he)⟩

theorem special_card (h : OrbitInput dp γ) :
    (selected dp γ ∅).toFinset.card = countPBP dp γ := by
  rw [List.toFinset_card_of_nodup (selected_nodup ..), selected_length h (empty_mem ..)]

theorem missing_card (h : OrbitInput dp γ) :
    ((reference dp γ).toFinset \ (selected dp γ ∅).toFinset).card =
      countPBP dp γ * (2 ^ (primitivePairs dp γ).card - 1) := by
  rw [Finset.card_sdiff_of_subset (special_subset h), reference_card h, special_card h,
    Nat.mul_sub, Nat.mul_one]

theorem special_eq_iff (h : OrbitInput dp γ) :
    (selected dp γ ∅).toFinset = (reference dp γ).toFinset ↔ primitivePairs dp γ = ∅ := by
  constructor
  · intro he
    have hc := congrArg Finset.card he
    rw [special_card h, reference_card h] at hc
    have h₁ := Nat.eq_of_mul_eq_mul_left (count_positive h)
      ((Nat.mul_one (countPBP dp γ)).trans hc)
    by_contra hn
    have hp := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hn)
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hp).ne h₁
  · intro he
    apply Finset.eq_of_subset_of_card_le (special_subset h)
    simp [reference_card h, special_card h, he]

/-- A successful comparison in run_tests requires the direct call to return first. -/
def runTests (dp : DualPart) (γ : RootType) : Prop :=
  ∃ l, drcs dp γ = some l ∧ l.toFinset = (reference dp γ).toFinset

theorem direct_iff (h : OrbitInput dp γ) :
    drcs dp γ = some L ↔ (γ ≠ .D ∨ dp ≠ []) ∧ L = selected dp γ ∅ := by
  rw [drcs_eq, h.regular]
  split
  · next hx => simp [hx.1, hx.2]
  · next hx => simp [not_and_or.mp hx, eq_comm]

theorem run_tests_iff (h : OrbitInput dp γ) :
    runTests dp γ ↔ (γ ≠ .D ∨ dp ≠ []) ∧ primitivePairs dp γ = ∅ := by
  simp only [runTests, direct_iff h]
  constructor
  · rintro ⟨_,⟨hs,rfl⟩,he⟩
    exact ⟨hs,(special_eq_iff h).mp he⟩
  · rintro ⟨hs,he⟩
    exact ⟨_,⟨hs,rfl⟩,(special_eq_iff h).mpr he⟩

/-- The two differences printed by run_tests when the direct call returns. -/
theorem direct_differences (h : OrbitInput dp γ) (hl : drcs dp γ = some L) :
    L.toFinset \ (reference dp γ).toFinset = ∅ ∧
    ((reference dp γ).toFinset \ L.toFinset).card =
      countPBP dp γ * (2 ^ (primitivePairs dp γ).card - 1) := by
  rw [((direct_iff h).mp hl).2, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨special_subset h, missing_card h⟩

/-- The quantities computed before the optional callback in verify_pbp_bijection. -/
def total (dp : DualPart) (γ : RootType) : ℕ :=
  ((rows dp γ).map fun z ↦ z.2.length).sum

def InternalChecks (h : OrbitInput dp γ) : Prop :=
  (∀ w l, (w,l) ∈ rows dp γ → l.length = (selected dp γ ∅).length) ∧
  total dp γ = (selected dp γ ∅).length * 2 ^ (ppidx dp γ).length ∧
  (graph h).length = total dp γ

theorem total_eq (h : OrbitInput dp γ) :
    total dp γ = (graph h).length := by
  have hlen := congrArg List.length (rows_flat h)
  rw [List.length_map, List.length_flatMap] at hlen
  exact hlen

theorem internal_checks (h : OrbitInput dp γ) : InternalChecks h := by
  have hs := selected_length h (empty_mem ..)
  refine ⟨?_,?_,(total_eq h).symm⟩
  · intro w l hl
    obtain ⟨hw,rfl⟩ := (mem_rows h).mp hl
    exact (selected_length h hw).trans hs.symm
  · have hc := (reference_perm h).length_eq
    rw [reference, List.length_map, List.length_map, total_size h] at hc
    rw [total_eq h, ← hc, hs, ← ppidx_eq h.parity,
      List.toFinset_card_of_nodup (ppidx_nodup dp γ)]

/-- The missing and extra sets in the order used by verify_pbp_bijection. -/
def CallbackChecks (h : OrbitInput dp γ) (l : List DRC) : Prop :=
  (l.map normalize).toFinset \ ((graph h).map Prod.fst).toFinset = ∅ ∧
    ((graph h).map Prod.fst).toFinset \ (l.map normalize).toFinset = ∅

theorem callback_checks_iff (h : OrbitInput dp γ) (l : List DRC) :
    CallbackChecks h l ↔ (l.map normalize).toFinset = (reference dp γ).toFinset := by
  rw [CallbackChecks, Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset,
    reference_eq_keys h]
  exact ⟨fun z ↦ Finset.Subset.antisymm z.1 z.2, fun he ↦ ⟨he.le,he.ge⟩⟩

/-- The standalone callback has no missing key. Its extra keys in the dictionary are
exactly the words from nonempty selections. -/
theorem standalone_differences (h : OrbitInput dp γ) (hl : drcs dp γ = some L) :
    (L.map normalize).toFinset \ ((graph h).map Prod.fst).toFinset = ∅ ∧
    (((graph h).map Prod.fst).toFinset \ (L.map normalize).toFinset).card =
      countPBP dp γ * (2 ^ (primitivePairs dp γ).card - 1) := by
  have hn : L.map normalize = L := by
    rw [((direct_iff h).mp hl).2, normalize_selected]
  rw [hn, ← reference_eq_keys h]
  exact direct_differences h hl

/-- Both callbacks are called with dpart and rtype only. A failed direct call cannot
satisfy the verifier. In the package branch reference already has empty words removed. -/
inductive Callback
  | absent
  | package
  | standalone
  deriving DecidableEq

def verify (h : OrbitInput dp γ) (c : Callback) : Prop :=
  InternalChecks h ∧
    match c with
    | .absent => True
    | .package => CallbackChecks h (reference dp γ)
    | .standalone => ∃ l, drcs dp γ = some l ∧ CallbackChecks h l

theorem verify_iff (h : OrbitInput dp γ) (c : Callback) :
    verify h c ↔ c ≠ .standalone ∨ (γ ≠ .D ∨ dp ≠ []) ∧ primitivePairs dp γ = ∅ := by
  unfold verify
  rw [and_iff_right (internal_checks h)]
  cases c with
  | absent => simp
  | package => simp [callback_checks_iff, reference, Function.comp_def, normalize_packed]
  | standalone =>
    simp only [ne_eq, not_true_eq_false, false_or, callback_checks_iff h, direct_iff h]
    constructor
    · rintro ⟨_,⟨hs,rfl⟩,he⟩
      rw [normalize_selected] at he
      exact ⟨hs,(special_eq_iff h).mp he⟩
    · rintro ⟨hs,he⟩
      refine ⟨_,⟨hs,rfl⟩,?_⟩
      rw [normalize_selected, special_eq_iff h]
      exact he

end BMSZ.Counting.LegacyComparison
