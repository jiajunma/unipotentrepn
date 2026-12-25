import CombUnipotent.CountingProof.AUnitary
import CombUnipotent.Orbit.Signed

/-! # Unitary paintings and ordinary signed Young diagrams (7.11)

There are no row parity restrictions on unitary signed diagrams.
For each length, the final r's count the rows of positive first sign.
-/

namespace BMSZ.TypeA
open Orbit

variable {μ : YoungDiagram} {E : SYD}

/-- The shape is fixed exactly, so there are no trailing blank groups. -/
abbrev Signed (μ : YoungDiagram) := {E : SYD // E.cols = μ.colLens}

theorem len_cols (E : SYD) : E.cols.length = E.length := by
  induction E <;> simp_all [SYD.cols]

theorem cols_succ (E : SYD) (i : ℕ) :
    E.cols.getD i 0 = (E.value i).1 + (E.value i).2 + E.cols.getD (i+1) 0 := by
  induction i generalizing E with
  | zero =>
    change first E.cols = _ + second E.cols
    rw [SYD.first_cols,SYD.second_cols,SYD.rows_split,SYD.value_zero]
  | succ i ih =>
    cases E with
    | nil => simp [SYD.cols,SYD.value]
    | cons a E =>
      simpa only [SYD.cols,List.getD_cons_succ,SYD.value_succ,List.tail_cons] using ih E

theorem Signed.length (e : Signed μ) : e.val.length = μ.transpose.colLen 0 := by
  rw [← len_cols,e.property,YoungDiagram.colLens,YoungDiagram.rowLens,List.length_map,List.length_range]

theorem Signed.total (e : Signed μ) (i : ℕ) :
    (e.val.value i).1 + (e.val.value i).2 = multiplicity μ.transpose i := by
  rw [SYD.row_count,e.property,YoungDiagram.colLens_getD,YoungDiagram.colLens_getD,
    multiplicity,YoungDiagram.rowLen_transpose,YoungDiagram.rowLen_transpose]

theorem columns_of_totals (hl : E.length = μ.transpose.colLen 0)
    (ht : ∀ i < E.length, (E.value i).1 + (E.value i).2 = multiplicity μ.transpose i) :
    E.cols = μ.colLens := by
  have hw : μ.colLens.length = E.length := by
    rw [YoungDiagram.colLens,YoungDiagram.rowLens,List.length_map,List.length_range,hl]
  have hv (k i : ℕ) (hk : E.length ≤ i+k) : E.cols.getD i 0 = μ.colLen i := by
    induction k generalizing i with
    | zero =>
      have h : μ.transpose.colLen 0 ≤ i := by omega
      have he := row_zero h
      rw [YoungDiagram.rowLen_transpose] at he
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [len_cols]; omega),he]
      rfl
    | succ k ih =>
      by_cases hi : i < E.length
      · rw [cols_succ,ht i hi,ih (i+1) (by omega),multiplicity,
          YoungDiagram.rowLen_transpose,YoungDiagram.rowLen_transpose]
        exact Nat.sub_add_cancel (μ.colLen_anti i (i+1) (by omega))
      · exact ih i (by omega)
  apply List.ext_getElem ((len_cols E).trans hw.symm)
  intro i hi hi'
  have he := (hv E.length i (by omega)).trans (μ.colLens_getD i).symm
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',
    Option.getD_some] using he

def Signed.cuts (e : Signed μ) : CutsA μ.transpose :=
  fun i ↦ ⟨(e.val.value i).1,by have := e.total i; omega⟩

def ofCuts (μ : YoungDiagram) (t : CutsA μ.transpose) : SYD :=
  List.ofFn fun i ↦ ((t i).val,multiplicity μ.transpose i - t i)

theorem ofCuts_val (t : CutsA μ.transpose) (i : Fin (μ.transpose.colLen 0)) :
    (ofCuts μ t).value i = ((t i).val,multiplicity μ.transpose i - t i) := by
  have hi : i.val < (ofCuts μ t).length := by simpa [ofCuts] using i.isLt
  simp only [SYD.value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_ofFn _

def signed (μ : YoungDiagram) (t : CutsA μ.transpose) : Signed μ := by
  have hl : (ofCuts μ t).length = μ.transpose.colLen 0 := by simp [ofCuts]
  refine ⟨ofCuts μ t,columns_of_totals hl ?_⟩
  intro i hi
  rw [hl] at hi
  have he := ofCuts_val (μ := μ) t ⟨i,hi⟩
  simp only at he
  rw [he]
  have : (t ⟨i,hi⟩).val < multiplicity μ.transpose i + 1 := (t ⟨i,hi⟩).isLt
  simp only
  omega

theorem signed_cuts (e : Signed μ) : signed μ e.cuts = e := by
  apply Subtype.ext
  change ofCuts μ e.cuts = e.val
  apply List.ext_getElem (by simp [ofCuts,e.length])
  intro i hi hj
  let k : Fin (μ.transpose.colLen 0) := ⟨i,by rw [← e.length]; exact hj⟩
  have he := ofCuts_val (μ := μ) e.cuts k
  change (ofCuts μ e.cuts).value i =
    ((e.val.value i).1,multiplicity μ.transpose i - (e.val.value i).1) at he
  rw [← e.total,Nat.add_sub_cancel_left,Prod.mk.eta] at he
  simpa only [SYD.value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] using he

theorem cuts_signed (t : CutsA μ.transpose) : (signed μ t).cuts = t := by
  funext i
  apply Fin.ext
  exact congrArg Prod.fst (ofCuts_val (μ := μ) t i)

def signedEquiv (μ : YoungDiagram) : CutsA μ.transpose ≃ Signed μ :=
  ⟨signed μ,Signed.cuts,cuts_signed,signed_cuts⟩

def unitaryEquiv (μ : YoungDiagram) : UA μ ≃ Signed μ :=
  ((unitaryFlip μ).trans (realEquiv μ.transpose)).trans (signedEquiv μ)

instance (μ : YoungDiagram) : Finite (Signed μ) :=
  Finite.of_equiv _ (unitaryEquiv μ)

theorem unitary_value (u : UA μ) (i : ℕ) :
    ((unitaryEquiv μ u).val.value i).1 =
      μ.colLen i - (unitaryFlip μ u).erase.val.rowLen i := by
  by_cases hi : i < μ.transpose.colLen 0
  · have he := cuts_signed (μ := μ) (realEquiv μ.transpose (unitaryFlip μ u))
    have hv := congrArg Fin.val (congrFun he ⟨i,hi⟩)
    rw [← μ.rowLen_transpose i]
    exact hv
  · have h := row_zero (le_of_not_gt hi)
    have h' := (unitaryEquiv μ u).total i
    rw [multiplicity,h] at h'
    rw [YoungDiagram.rowLen_transpose] at h
    omega

end BMSZ.TypeA
