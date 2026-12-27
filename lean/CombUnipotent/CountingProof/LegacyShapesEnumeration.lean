import CombUnipotent.CountingProof.LegacyShapes
import Mathlib.Data.List.Sublists

/-! # The two orders of enumeration of the ordered Weyl keys -/

namespace BMSZ.Counting.LegacyShapes

open DualPart

variable {xs : List ℕ} {w : PPSet} {dp : DualPart} {γ : RootType}

/-- The j-th least significant bit selects item j of the index list. -/
def mask (xs : List ℕ) (m : ℕ) : PPSet :=
  (Finset.univ.filter (fun j : Fin xs.length ↦ m.testBit j.val)).image xs.get

def masks (xs : List ℕ) : List PPSet :=
  (List.range (2 ^ xs.length)).map (mask xs)

theorem get_mem_mask (h : xs.Nodup) (m : ℕ) (j : Fin xs.length) :
    xs.get j ∈ mask xs m ↔ m.testBit j.val = true := by
  simp only [mask, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    (List.nodup_iff_injective_get.mp h).eq_iff, exists_eq_right]

theorem masks_nodup (h : xs.Nodup) : (masks xs).Nodup := by
  rw [masks, List.nodup_map_iff_inj_on List.nodup_range]
  intro m hm n hn he
  have hm : m < 2 ^ xs.length := List.mem_range.mp hm
  have hn : n < 2 ^ xs.length := List.mem_range.mp hn
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < xs.length
  · have hh := get_mem_mask h m ⟨j,hj⟩
    rw [he, get_mem_mask h] at hh
    exact Bool.eq_iff_iff.mpr hh.symm
  have hl : 2 ^ xs.length ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) (le_of_not_gt hj)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (hm.trans_le hl), Nat.div_eq_of_lt (hn.trans_le hl)]

theorem masks_eq (h : xs.Nodup) : (masks xs).toFinset = xs.toFinset.powerset := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact List.mem_toFinset.mpr (List.get_mem _ _)
  · rw [List.toFinset_card_of_nodup (masks_nodup h), Finset.card_powerset,
      List.toFinset_card_of_nodup h]
    simp [masks]

/-- Combinations of a fixed size in lexicographic order of positions. -/
def choose (n : ℕ) (xs : List ℕ) : List (List ℕ) := (xs.sublistsLen n).reverse

theorem choose_cons (n i : ℕ) (xs : List ℕ) :
    choose (n+1) (i::xs) =
    (choose n xs).map (i :: ·) ++ choose (n+1) xs := by
  simp [choose, List.sublistsLen_succ_cons]

def combinations (xs : List ℕ) : List PPSet :=
  ((List.range (xs.length+1)).flatMap fun n ↦ choose n xs).map List.toFinset

theorem combinations_length (xs : List ℕ) : (combinations xs).length = 2 ^ xs.length := by
  have hp : ((List.range (xs.length+1)).flatMap fun n ↦ choose n xs).Perm xs.sublists' :=
    (List.Perm.flatMap_left _ (fun n _ ↦ List.reverse_perm (xs.sublistsLen n))).trans
      (List.range_bind_sublistsLen_perm xs)
  rw [combinations, List.length_map, hp.length_eq, List.length_sublists']

theorem combinations_eq (xs : List ℕ) : (combinations xs).toFinset = xs.toFinset.powerset := by
  ext w
  simp only [combinations, List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_range,
    choose, List.mem_reverse, List.mem_sublistsLen, Finset.mem_powerset]
  constructor
  · rintro ⟨ys, ⟨_, _, hy, _⟩, rfl⟩ i hi
    exact List.mem_toFinset.mpr (hy.subset (List.mem_toFinset.mp hi))
  intro hw
  let ys := xs.filter fun i ↦ decide (i ∈ w)
  have hs : ys.Sublist xs := List.filter_sublist
  refine ⟨ys, ⟨ys.length, Nat.lt_succ_of_le hs.length_le, hs, rfl⟩, ?_⟩
  ext i
  simpa [ys] using (and_iff_right_of_imp (fun h : i ∈ w ↦ List.mem_toFinset.mp (hw h)))

theorem combinations_nodup (h : xs.Nodup) : (combinations xs).Nodup := by
  have he : (combinations xs).toFinset.card = (combinations xs).length := by
    rw [combinations_eq, Finset.card_powerset, List.toFinset_card_of_nodup h,
      combinations_length]
  rw [List.card_toFinset] at he
  exact List.nodup_iff_length_dedup_eq.mpr he

theorem combinations_perm_masks (h : xs.Nodup) : (combinations xs).Perm (masks xs) := by
  apply (List.perm_ext_iff_of_nodup (combinations_nodup h) (masks_nodup h)).mpr
  intro w
  rw [← List.mem_toFinset, ← List.mem_toFinset (l := masks xs), masks_eq h, combinations_eq]

/-- The order used by standalone._allsubsets. -/
def choices (dp : DualPart) (γ : RootType) := masks (ppidx dp γ)

/-- The key-value writes of standalone.dpart2Wrepns_with_wp. -/
def writes (dp : DualPart) (γ : RootType) :=
  (choices dp γ).map fun u ↦ (u, key dp γ u)

/-- The list in standalone.dpart2Wrepns. -/
def standalone (dp : DualPart) (γ : RootType) :=
  (choices dp γ).map (key dp γ)

/-- The list in drc.dualpart2Wrepn. -/
def package (dp : DualPart) (γ : RootType) :=
  (combinations (ppidx dp γ)).map (key dp γ)

theorem choices_eq (h : GoodParity dp γ) :
    (choices dp γ).toFinset = selections dp γ := by
  rw [choices, masks_eq (ppidx_nodup dp γ), ppidx_eq h, selections]

theorem mem_choices (h : GoodParity dp γ) : w ∈ choices dp γ ↔ w ∈ selections dp γ := by
  rw [← List.mem_toFinset, choices_eq h]

theorem writes_nodup (dp : DualPart) (γ : RootType) :
    ((writes dp γ).map Prod.fst).Nodup := by
  simpa [writes, Function.comp_def, choices] using masks_nodup (ppidx_nodup dp γ)

theorem mem_writes (h : GoodParity dp γ) (w : PPSet) (k : DualPart × DualPart) :
    (w,k) ∈ writes dp γ ↔ w ∈ selections dp γ ∧ k = columnLists dp γ w := by
  simp [writes, mem_choices h, key_eq, eq_comm]

theorem writes_values (dp : DualPart) (γ : RootType) :
    (writes dp γ).map Prod.snd = standalone dp γ := by
  simp [writes, standalone, Function.comp_def]

theorem standalone_nodup (h : GoodParity dp γ) : (standalone dp γ).Nodup := by
  rw [standalone, choices, List.nodup_map_iff_inj_on (masks_nodup (ppidx_nodup dp γ))]
  intro u hu v hv he
  exact (key_eq_iff ((mem_choices h).mp hu) ((mem_choices h).mp hv)).mp he

theorem package_perm (dp : DualPart) (γ : RootType) :
    (package dp γ).Perm (standalone dp γ) :=
  (combinations_perm_masks (ppidx_nodup dp γ)).map _

theorem package_nodup (h : GoodParity dp γ) : (package dp γ).Nodup :=
  (package_perm dp γ).nodup_iff.mpr (standalone_nodup h)

theorem standalone_eq (h : GoodParity dp γ) :
    (standalone dp γ).toFinset = (selections dp γ).image (columnLists dp γ) := by
  ext k
  simp [standalone, mem_choices h, key_eq]

theorem package_eq (h : GoodParity dp γ) :
    (package dp γ).toFinset = (selections dp γ).image (columnLists dp γ) := by
  rw [← standalone_eq h]
  ext k
  simp only [List.mem_toFinset, (package_perm dp γ).mem_iff]

theorem lengths (h : GoodParity dp γ) :
    (writes dp γ).length = 2 ^ (primitivePairs dp γ).card ∧
    (standalone dp γ).length = 2 ^ (primitivePairs dp γ).card ∧
    (package dp γ).length = 2 ^ (primitivePairs dp γ).card := by
  rw [(package_perm dp γ).length_eq, ← ppidx_eq h,
    List.toFinset_card_of_nodup (ppidx_nodup dp γ)]
  simp [writes, standalone, choices, masks]

theorem empty_results (γ : RootType) :
    writes [] γ = [(∅, ([], []))] ∧
    standalone [] γ = [([], [])] ∧ package [] γ = [([], [])] := by
  have h : ppidx [] γ = [] := by
    cases γ <;> simp [ppidx, Construction.LegacyAC.pairs, regular]
  simp [writes, standalone, package, choices, masks, combinations, h, choose,
    List.range_succ, empty_key, mask]

theorem choices_perm (h : GoodParity dp γ) :
    (choices dp γ).Perm (selectionList dp γ) := by
  apply (List.perm_ext_iff_of_nodup (masks_nodup (ppidx_nodup dp γ))
    (nodup_selectionList dp γ)).mpr
  intro w
  exact (mem_choices h).trans (mem_selectionList dp γ w).symm

/-- A complete painting on its own two shapes records its choice even
when the decoration is removed. This concerns the source of the bijection
and does not apply to markings of the special shape at the target. -/
theorem family_fst_nodup (dp : DualPart) (γ : RootType) :
    ((family dp γ).map Prod.fst).Nodup := by
  rw [List.nodup_map_iff_inj_on (nodup_family dp γ)]
  rintro ⟨τ, u⟩ hu ⟨υ, v⟩ hv he
  change τ = υ at he
  subst υ
  obtain ⟨hu, _, hs, _⟩ := (mem_family _ _ _ _).mp hu
  obtain ⟨hv, _, ht, _⟩ := (mem_family _ _ _ _).mp hv
  exact Prod.ext rfl (Weyl.detects ((mem_selections _ _ _).mpr hu)
    ((mem_selections _ _ _).mpr hv) (hs.symm.trans ht))

theorem paintings_nodup (h : GoodParity dp γ) :
    ((choices dp γ).flatMap (atSelection dp γ)).Nodup := by
  apply ((choices_perm h).flatMap_right (atSelection dp γ)).nodup_iff.mpr
  simpa [family, List.map_flatMap, Function.comp_def] using family_fst_nodup dp γ

end BMSZ.Counting.LegacyShapes
