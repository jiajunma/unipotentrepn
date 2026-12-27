import CombUnipotent.CountingProof.LegacyStarFill
import CombUnipotent.CountingProof.LegacyDigits

/-! # The concrete vector iterator in the two quaternionic filling rules -/

noncomputable section
namespace BMSZ.Counting.LegacyStarFill
open Pieri LegacyDigits
open scoped Classical
variable {P Q : YoungDiagram} {j : ℕ} {l : List ℕ}

/-- Length of the regularized column list. -/
theorem cols_bound (Q : YoungDiagram) : Bound (Q.rowLen 0) Q := by
  intro k hk
  by_contra! hn
  have ht := Nat.pos_of_ne_zero hn
  rw [← YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_rowLen] at ht
  omega

def bounds (Q : YoungDiagram) : List ℕ :=
  (List.range (Q.rowLen 0)).map fun k ↦ Q.colLen k - Q.colLen (k+1)

theorem valid_iff :
    List.Forall₂ (· ≤ ·) l (bounds Q) ↔ l.length = Q.rowLen 0 ∧
      ∀ k, l.getD k 0 ≤ Q.colLen k - Q.colLen (k+1) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hl,h⟩
    have hw : l.length = Q.rowLen 0 := hl.trans (by simp [bounds])
    refine ⟨hw,fun k ↦ ?_⟩
    by_cases hk : k < l.length
    · have hb := h k hk (by omega)
      simpa [bounds,List.getD_eq_getElem?_getD,hk] using hb
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt hk)]
  · rintro ⟨hl,h⟩
    refine ⟨by simp [bounds,hl],fun k hk _ ↦ ?_⟩
    simpa [bounds,List.getD_eq_getElem?_getD,hk] using h k

def encode (d : Deletions Q) : List ℕ :=
  (List.range (Q.rowLen 0)).map d.val

theorem encode_get (d : Deletions Q) (k : ℕ) : (encode d).getD k 0 = d.val k := by
  by_cases hk : k < Q.rowLen 0
  · simp [encode,List.getD_eq_getElem?_getD,hk]
  · have hm := d.property k
    rw [cols_bound Q k (le_of_not_gt hk)] at hm
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none
      (show (encode d).length ≤ k by simp [encode]; omega)]
    simp only [Option.getD_none]
    omega

def vectors (Q : YoungDiagram) : {l : List ℕ // l ∈ rDigits (bounds Q)} ≃ Deletions Q where
  toFun v := ⟨fun k ↦ v.val.getD k 0,(valid_iff.mp (mem_rDigits.mp v.property)).2⟩
  invFun d := ⟨encode d,mem_rDigits.mpr (valid_iff.mpr ⟨by simp [encode],
    fun k ↦ by rw [encode_get]; exact d.property k⟩)⟩
  left_inv v := by
    have hw := (valid_iff.mp (mem_rDigits.mp v.property)).1
    apply Subtype.ext
    apply List.ext_getElem
    · simp [encode,hw]
    · intro k _ hk
      simp [encode,List.getD_eq_getElem?_getD,hk]
  right_inv d := Subtype.ext (funext (encode_get d))

def vectorsList (Q : YoungDiagram) : List (Deletions Q) :=
  (rDigits (bounds Q)).attach.map (vectors Q)

theorem mem_vectorsList (d : Deletions Q) : d ∈ vectorsList Q :=
  List.mem_map.mpr ⟨(vectors Q).symm d,List.mem_attach _ _,Equiv.apply_symm_apply _ _⟩

theorem nodup_vectorsList (Q : YoungDiagram) : (vectorsList Q).Nodup :=
  List.Nodup.map (vectors Q).injective (List.nodup_attach.mpr (nodup_rDigits _))

/-- Column loop in fill_rdot, after removing empty trailing columns. -/
def test (A B : YoungDiagram) : Bool :=
  (List.range (max (A.rowLen 0) (B.rowLen 0))).all fun j ↦
    decide (A.colLen j ≥ B.colLen j ∧
      (A.colLen j : ℤ) - B.colLen j ≤ (A.colLen j : ℤ) - A.colLen (j+1))

theorem test_iff (A B : YoungDiagram) :
    test A B = true ↔ RDot A.colLen B.colLen := by
  simp only [test,List.all_eq_true,List.mem_range,decide_eq_true_eq,RDot]
  constructor
  · intro h j
    by_cases hj : j < max (A.rowLen 0) (B.rowLen 0)
    · exact h j hj
    · rw [cols_bound A j (by omega),cols_bound A (j+1) (by omega),cols_bound B j (by omega)]
      simp
  · exact fun h j _ ↦ h j

def testCS (P : YoungDiagram) (d : Deletions Q) := test d.retained P
def testDS (P : YoungDiagram) (d : Deletions Q) := test P d.retained

theorem testCS_iff (P : YoungDiagram) (d : Deletions Q) :
    testCS P d = true ↔ RDot d.height P.colLen := by
  rw [testCS,test_iff,show d.retained.colLen = d.height from funext d.col]

theorem testDS_iff (P : YoungDiagram) (d : Deletions Q) :
    testDS P d = true ↔ RDot P.colLen d.height := by
  rw [testDS,test_iff,show d.retained.colLen = d.height from funext d.col]

def choicesCS (P Q : YoungDiagram) : List (CS P Q) :=
  ((vectorsList Q).filter (testCS P)).attachWith (fun d ↦ RDot d.height P.colLen)
    (fun _ h ↦ (testCS_iff _ _).mp (List.mem_filter.mp h).2)

def choicesDS (P Q : YoungDiagram) : List (DS P Q) :=
  ((vectorsList Q).filter (testDS P)).attachWith (fun d ↦ RDot P.colLen d.height)
    (fun _ h ↦ (testDS_iff _ _).mp (List.mem_filter.mp h).2)

theorem mem_choicesCS (d : CS P Q) : d ∈ choicesCS P Q := by
  rw [choicesCS]
  unfold CS at *
  rw [List.mem_attachWith,List.mem_filter]
  exact ⟨mem_vectorsList _,(testCS_iff _ _).mpr d.property⟩

theorem mem_choicesDS (d : DS P Q) : d ∈ choicesDS P Q := by
  rw [choicesDS]
  unfold DS at *
  rw [List.mem_attachWith,List.mem_filter]
  exact ⟨mem_vectorsList _,(testDS_iff _ _).mpr d.property⟩

def listCS (P Q : YoungDiagram) : List (PaperC P Q) := (choicesCS P Q).map (fillCS P Q)
def listDS (P Q : YoungDiagram) : List (PaperD P Q) := (choicesDS P Q).map (fillDS P Q)

theorem mem_listCS (a : PaperC P Q) : a ∈ listCS P Q :=
  List.mem_map.mpr ⟨(fillCS P Q).symm a,mem_choicesCS _,Equiv.apply_symm_apply _ _⟩

theorem mem_listDS (a : PaperD P Q) : a ∈ listDS P Q :=
  List.mem_map.mpr ⟨(fillDS P Q).symm a,mem_choicesDS _,Equiv.apply_symm_apply _ _⟩

theorem nodup_listCS (P Q : YoungDiagram) : (listCS P Q).Nodup := by
  apply List.Nodup.map (fillCS P Q).injective
  rw [choicesCS]
  unfold CS at *
  rw [List.nodup_attachWith]
  exact (nodup_vectorsList Q).filter _

theorem nodup_listDS (P Q : YoungDiagram) : (listDS P Q).Nodup := by
  apply List.Nodup.map (fillDS P Q).injective
  rw [choicesDS]
  unfold DS at *
  rw [List.nodup_attachWith]
  exact (nodup_vectorsList Q).filter _

open DualPart Orbit Quaternionic
variable {xs : DualPart}

/-- The count in an ordered signature bin, with absent keys read as zero. -/
def count_signs {α : Type} (form : α → Signs) (l : List α) (z : Signs) : ℕ :=
  (l.filter fun a ↦ decide (form a = z)).length

theorem count_signs_eq {α : Type} (f : α → Signs) (l : List α)
    (hm : ∀ a, a ∈ l) (hn : l.Nodup) (z : Signs) :
    count_signs f l z = Nat.card {a // f a = z} := by
  let e : ↥(l.filter fun a ↦ decide (f a = z)).toFinset ≃ {a // f a = z} :=
    Equiv.subtypeEquiv (Equiv.refl α) fun a ↦ by simp [hm a]
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup (hn.filter _)]
  rfl

/-- Counting the emitted CS list, using the empty-selection shape. -/
theorem signsCS (h : OrbitInput xs .C) (z : Signs) :
    count_signs gp_form_CS (listCS (L xs .C ∅) (R xs .C ∅)) z = countC xs z := by
  rw [count_signs_eq _ _ mem_listCS (nodup_listCS _ _)]
  have he (a : OriginalC xs ∅) :
      gp_form_CS a = z ↔ (constructionC h a).2.sign = z := by
    rw [form_CS]
    exact (congrArg (· = z) (columnsC_sign h a)).symm.to_iff
  rw [Nat.card_congr ((constructionC h).subtypeEquiv (p := fun a ↦ gp_form_CS a = z)
    (q := fun t ↦ t.2.sign = z) he),countC_eq h]

/-- Counting the emitted DS list, also for the empty partition. -/
theorem signsDS (h : OrbitInput xs .D) (z : Signs) :
    count_signs gp_form_DS (listDS (L xs .D ∅) (R xs .D ∅)) z = countD xs z := by
  rw [count_signs_eq _ _ mem_listDS (nodup_listDS _ _)]
  have he (a : OriginalD xs ∅) :
      gp_form_DS a = z ↔ (constructionD h a).2.signature = z := by
    rw [form_DS]
    exact (congrArg (· = z) (columnsD_sign h a)).symm.to_iff
  rw [Nat.card_congr ((constructionD h).subtypeEquiv (p := fun a ↦ gp_form_DS a = z)
    (q := fun t ↦ t.2.signature = z) he),countD_eq h]

/-- A nonempty selection contributes no rows to the signature table. -/
theorem listCS_nil (h : OrbitInput xs .C) {w : PPSet}
    (hw : w ∈ selections xs .C) (hne : w ≠ ∅) :
    listCS (L xs .C w) (R xs .C w) = [] := by
  cases he : listCS (L xs .C w) (R xs .C w) with
  | nil => rfl
  | cons a l => exact (hne (paper_selection_C h hw a)).elim

theorem listDS_nil (h : OrbitInput xs .D) {w : PPSet}
    (hw : w ∈ selections xs .D) (hne : w ≠ ∅) :
    listDS (L xs .D w) (R xs .D w) = [] := by
  cases he : listDS (L xs .D w) (R xs .D w) with
  | nil => rfl
  | cons a l => exact (hne (paper_selection_D h hw a)).elim

end BMSZ.Counting.LegacyStarFill
