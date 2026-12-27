import CombUnipotent.CountingProof.LegacyStarCounts
import CombUnipotent.CountingProof.LegacyEnumeration
import CombUnipotent.CountingProof.LegacyStarFillDigits
import CombUnipotent.CountingProof.LegacyShapesEnumeration
import CombUnipotent.CountingProof.LegacyTagCount

/-!
# A complete signature column in the original enumeration

For B the package assigns the unique exterior tag with even first
coordinate. Every other column uses the requested order. The outer
list of keys is the one indexed by combinations, including in the
two quaternionic cases.
-/

namespace BMSZ.Counting.LegacyFill
open DualPart Orbit SignatureCounts LegacyShapes
open Pieri (L R)
open Analysis (Kind)
open LegacyStarFill (count_signs count_signs_eq)

variable {γ : RootType} {P Q : YoungDiagram} {xs : DualPart}
  {w : PPSet} {s : Kind} {z : Signs}

def byMask (xs : DualPart) (γ : RootType) : List PBP :=
  (choices xs γ).flatMap fun w ↦ fill γ (L xs γ w) (R xs γ w)

def bySize (xs : DualPart) (γ : RootType) : List PBP :=
  (combinations (ppidx xs γ)).flatMap fun w ↦ fill γ (L xs γ w) (R xs γ w)

theorem byMask_perm (h : GoodParity xs γ) :
    (byMask xs γ).Perm ((family xs γ).map Prod.fst) := by
  simp [family, List.map_flatMap, Function.comp_def]
  exact (List.Perm.flatMap_left _ fun w _ ↦ enumeration γ (L xs γ w) (R xs γ w)).trans
    ((choices_perm h).flatMap_right (atSelection xs γ))

theorem bySize_perm (h : GoodParity xs γ) :
    (bySize xs γ).Perm ((family xs γ).map Prod.fst) :=
  ((combinations_perm_masks (ppidx_nodup xs γ)).flatMap_right
    (fun w ↦ fill γ (L xs γ w) (R xs γ w))).trans (byMask_perm h)

theorem bySize_nodup (h : GoodParity xs γ) : (bySize xs γ).Nodup :=
  (bySize_perm h).nodup_iff.mpr (family_fst_nodup xs γ)

theorem total_size (h : OrbitInput xs γ) :
    (bySize xs γ).length = countPBP xs γ * 2 ^ (primitivePairs xs γ).card := by
  rw [(bySize_perm h.parity).length_eq, List.length_map, (countPBP_decorated h).1]

/-- The two strings of columns are viewed on the cells of the two shapes. -/
def untagged (γ : RootType) (P Q : YoungDiagram) : List (Cells.Ordinary γ P Q) :=
  (traces γ P Q).attach.map ((runEquiv γ P Q).trans (Cells.ordinary γ P Q))

theorem mem_untagged (a : Cells.Ordinary γ P Q) : a ∈ untagged γ P Q := by
  let e := (runEquiv γ P Q).trans (Cells.ordinary γ P Q)
  exact List.mem_map.mpr ⟨e.symm a, List.mem_attach _ _,e.apply_symm_apply _⟩

theorem nodup_untagged (γ : RootType) (P Q : YoungDiagram) :
    (untagged γ P Q).Nodup :=
  (nodup_traces γ P Q).attach.map (Equiv.injective _)

def entry (xs : DualPart) (γ : RootType) (w : PPSet) (z : Signs) : ℕ :=
  count_signs Cells.weight (untagged γ (L xs γ w) (R xs γ w)) z

theorem entry_eq (xs : DualPart) (γ : RootType) (w : PPSet) (z : Signs) :
    entry xs γ w z = coeff (signatureTerms xs γ w) z := by
  rw [entry,count_signs_eq _ _ mem_untagged (nodup_untagged _ _ _),
    ← Nat.card_congr (Cells.ordinaryAt γ (L xs γ w) (R xs γ w) z),
    signatureTerms_coeff,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

def columnKey (s : Kind) (z : Signs) : Signs :=
  if s = .B then LegacyTag.normalize z else z

/-- The B entry is read from the table before either coordinate
normalization or summation over shapes. -/
def bEntry (xs : DualPart) (w : PPSet) (z : Signs) : ℕ :=
  count_signs LegacyTag.gpFormB (untagged .Bplus (L xs .Bplus w) (R xs .Bplus w)) z

theorem bEntry_eq (xs : DualPart) (w : PPSet) (z : Signs) :
    bEntry xs w z = Nat.card (LegacyTag.Row xs w z) :=
  count_signs_eq _ _ mem_untagged (nodup_untagged _ _ _) _

def reported (xs : DualPart) (s : Kind) (w : PPSet) (z : Signs) : ℕ :=
  match s with
  | .B => bEntry xs w z
  | .Cstar => count_signs LegacyStarFill.gp_form_CS
      (LegacyStarFill.listCS (L xs .C w) (R xs .C w)) z
  | .Dstar => count_signs LegacyStarFill.gp_form_DS
      (LegacyStarFill.listDS (L xs .D w) (R xs .D w)) z
  | t => entry xs (root t) w z

def columnSum (xs : DualPart) (s : Kind) (z : Signs) : ℕ :=
  ((combinations (ppidx xs (root s))).map fun w ↦ reported xs s w z).sum

theorem columnSum_eq (h : OrbitInput xs (root s)) (z : Signs) :
    columnSum xs s z = ∑ w ∈ selections xs (root s), reported xs s w z := by
  have hp := (combinations_perm_masks (ppidx_nodup xs (root s))).trans (choices_perm h.parity)
  rw [columnSum,(hp.map _).sum_eq,← List.sum_toFinset _ (nodup_selectionList xs (root s)),
    toFinset_selectionList]

/-- Every ordinary shape contributes the same number at the appropriate
column. A nonempty selection in a quaternionic type contributes zero. -/
theorem reported_eq (h : OrbitInput xs (root s)) (hz : Form xs s z)
    (hw : w ∈ selections xs (root s)) :
    reported xs s w (columnKey s z) =
      if quaternionic s = true ∧ w ≠ ∅ then 0 else specialCount xs s z := by
  have he : ∅ ∈ selections xs (root s) := Finset.mem_powerset.mpr (Finset.empty_subset _)
  cases s with
  | B =>
    change bEntry xs w (LegacyTag.normalize z) = _
    rw [bEntry_eq, LegacyTag.row_normalized xs w (LegacyTag.form_odd h hz)]
    exact (bdCount_eq (b := true) h hw z).trans (bdCount_eq (b := true) h he z).symm
  | D =>
    change entry xs .D w z = _
    rw [entry_eq]
    exact (bdCount_eq (b := false) h hw z).trans (bdCount_eq (b := false) h he z).symm
  | C =>
    change entry xs .C w z = _
    rw [entry_eq]
    exact (cmCount_eq (b := false) h hw z).trans (cmCount_eq (b := false) h he z).symm
  | M =>
    change entry xs .M w z = _
    rw [entry_eq]
    exact (cmCount_eq (b := true) h hw z).trans (cmCount_eq (b := true) h he z).symm
  | Cstar =>
    by_cases hw₀ : w = ∅
    · subst w
      exact LegacyStarFill.signsCS h z
    · simp [reported, quaternionic, hw₀, LegacyStarFill.listCS_nil h hw hw₀, count_signs]
  | Dstar =>
    by_cases hw₀ : w = ∅
    · subst w
      exact LegacyStarFill.signsDS h z
    · simp [reported, quaternionic, hw₀, LegacyStarFill.listDS_nil h hw hw₀, count_signs]

theorem sum_checked (h : OrbitInput xs (root s)) (hz : Form xs s z) (i : Branch) :
    count? xs s z i = some (columnSum xs s (columnKey s z)) := by
  have hv : DualOrbit xs (root s) ∧ Form xs s z := ⟨h.dualOrbit, hz⟩
  rw [count?, ite_eq_left hv, count_eq hv.1, good_only (s := s) h, goodCount,
    columnSum_eq h, Finset.sum_congr rfl (fun _ hw ↦ reported_eq h hz hw)]
  by_cases hq : quaternionic s = true
  · have he : ∅ ∈ selections xs (root s) := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [Finset.sum_eq_single_of_mem ∅ he]
    · simp [decorations, hq]
    · intro w _ hw
      simp [hq,hw]
  · simp [hq, decorations, card_selections]

/-- The polynomial or scalar displayed in the report is linked to the
full table by exactly the missing primitive choices. -/
theorem displayed_value (h : OrbitInput xs (root s)) (hz : Form xs s z)
    (hq : quaternionic s = false) :
    (columnSum xs s (columnKey s z) : ℤ) =
      Legacy.value xs s z * 2 ^ (Legacy.remaining xs s).card := by
  have he := Legacy.checked h hz hq .I
  rwa [sum_checked h hz .I, Option.map_some, Option.some.injEq] at he

theorem displayed_CS (h : OrbitInput xs .C) (hz : Form xs .Cstar z) :
    LegacyStar.coefficient xs z = some (columnSum xs .Cstar z : ℤ) := by
  rw [LegacyStar.cs_checked h hz .I, sum_checked h hz .I]
  rfl

theorem displayed_DS (h : OrbitInput xs .D) (hz : Form xs .Dstar z) :
    LegacyStar.countDS xs =
      if xs = [] then none else some (columnSum xs .Dstar z) := by
  rw [LegacyStar.ds_checked h hz .I, sum_checked h hz .I]
  rfl

theorem empty_DS :
    LegacyStar.countDS [] = none ∧ columnSum [] .Dstar (0,0) = 1 := by
  have h : OrbitInput [] .D := SplitZero.input 0
  have hz : Form [] .Dstar (0,0) := ⟨rfl,ok_zero _⟩
  have he := sum_checked h hz .I
  have hv : DualOrbit [] (root .Dstar) ∧ Form [] .Dstar (0,0) := ⟨h.dualOrbit,hz⟩
  rw [count?,ite_eq_left hv,count_eq hv.1,good_only (s := .Dstar) h,Option.some.injEq] at he
  refine ⟨by rw [displayed_DS h hz,ite_eq_left rfl],?_⟩
  change columnSum [] .Dstar (columnKey .Dstar (0,0)) = _
  rw [← he]
  simp [goodCount,decorations,specialCount,quaternionic,Quaternionic.countD_product h,
    Quaternionic.rowProduct]

end BMSZ.Counting.LegacyFill
