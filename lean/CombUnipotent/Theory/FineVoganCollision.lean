import CombUnipotent.Theory.FineVoganIndex

/-! # A type D collision after forgetting the pairing between sign and exponent -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open Orbit TypeA
namespace Collision

def rows : DualPart := [4,4,2,2,2,2]

theorem valid : DualOrbit rows (root .D) := by
  refine ⟨List.sortedGE_iff_pairwise.mpr (by decide),?_,by decide,?_⟩
  · simp [rows]
  intro k _
  by_cases he : k = 4
  · subst k; decide
  by_cases hf : k = 2
  · subst k; decide
  rw [List.count_eq_zero.mpr (by simp [rows,he,hf])]

theorem lengths : bad rows .D = [4,2,2] := rfl

private theorem columns (j : ℕ) : (badDiagram valid).colLen j = [4,2,2].getD j 0 :=
  column_diagram valid.gl_sorted j

def left : Strip (badDiagram valid) := by
  refine ⟨diagram [3,2,2] (List.sortedGE_iff_pairwise.mpr (by decide)),?_⟩
  intro j
  rw [columns,column_diagram]
  obtain _|_|_|j := j <;> first | decide | exact ⟨le_rfl,Nat.le_succ _⟩

def right : Strip (badDiagram valid) := by
  refine ⟨diagram [4,1,1] (List.sortedGE_iff_pairwise.mpr (by decide)),?_⟩
  intro j
  rw [columns,column_diagram]
  obtain _|_|_|j := j <;> first | decide | exact ⟨le_rfl,Nat.le_succ _⟩

def first : Bad.PAP (badDiagram valid) .D := left.paint

def second : Bad.PAP (badDiagram valid) .D := right.paint

theorem sign_left (j : Fin (bad rows .D).length) :
    labels valid first j = decide (j.val = 0) := by
  change left.paint.sign j.val = _
  rw [Bool.eq_iff_iff,AR.sign_iff,Strip.erase_paint,decide_eq_true_eq]
  simp only [left,columns,column_diagram]
  change Fin 3 at j
  fin_cases j <;> decide

theorem sign_right (j : Fin (bad rows .D).length) :
    labels valid second j = decide (j.val ≠ 0) := by
  change right.paint.sign j.val = _
  rw [Bool.eq_iff_iff,AR.sign_iff,Strip.erase_paint,decide_eq_true_eq]
  simp only [right,columns,column_diagram]
  change Fin 3 at j
  fin_cases j <;> decide

theorem same_index :
    FineCartan.rank valid first = 4 ∧ FineCartan.rank valid second = 4 := by
  unfold FineCartan.rank
  rw [← trivial_sum,← trivial_sum]
  simp_rw [sign_left,sign_right]
  rw [lengths]
  simp [Fin.sum_univ_succ]

theorem same_sign : (splitParam valid first).δ = (splitParam valid second).δ := by
  funext i
  rw [split_δ,split_δ]
  exact congrArg (fun r ↦ decide (r ≤ i.val)) (same_index.1.trans same_index.2.symm)

/-- The two lists of split exponents agree after a pure permutation. -/
theorem same_exponents :
    ∃ p : Equiv.Perm (Fin (nb rows .D)), ∀ i,
      (splitParam valid first).ν i = (splitParam valid second).ν (p i) := by
  refine ⟨(numbering valid first).symm.trans (numbering valid second),?_⟩
  intro i
  obtain ⟨t,rfl⟩ := (numbering valid first).surjective i
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,Param.ν,splitParam,parameter_twice]

theorem distinct : first ≠ second := by
  intro he
  have h := sign_left ⟨0,by decide⟩
  rw [he,sign_right] at h
  simp at h

/-- Both the compact sign and the infinitesimal weight orbit agree.
Nevertheless the joint split characters are in distinct Weyl orbits. -/
theorem separated :
    ¬ (relation .D (nb rows .D)).r (character (splitParam valid first))
      (character (splitParam valid second)) := by
  intro he
  apply distinct
  apply SplitX.parameter_injective valid
  apply SplitVogan.injective .D _
  exact @Quotient.sound _ (relation .D (nb rows .D)) _ _ he

end Collision

end BMSZ.Theory.FineVogan
