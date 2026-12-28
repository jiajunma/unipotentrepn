import CombUnipotent.Theory.SiegelJacobiEntry

/-! # Principal symmetric minors and vanishing off their support -/

noncomputable section

namespace BMSZ.Theory.SiegelJacobi
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric Matrix

variable {n r : ℕ}

def initial (h : r ≤ n) : Matrix (Fin r) (Fin r) (Entries (Fin n)) :=
  Matrix.of fun i j ↦ entry (Fin.castLE h i) (Fin.castLE h j)

def minor (n r : ℕ) : Entries (Fin n) := if h : r ≤ n then (initial h).det else 0

theorem minor_eq (h : r ≤ n) : minor n r = (initial h).det := dite_eq_left h

theorem minor_sym (h : r ≤ n) : Symmetric (minor n r) := by
  intro i j
  let B := Matrix.of fun k l ↦ pderiv (j,i) (initial h k l)
  rw [minor_eq h,partial_det _ (initial h) B (fun k l ↦ entry_sym _ _ i j),partial_det _ (initial h) B (by intros; rfl)]

theorem minor_support (h : r ≤ n) : Supported (head r) (minor n r) := by
  intro i hi j
  rw [← minor_sym h i j]
  have hn (k : Fin r) : Fin.castLE h k ≠ i := fun e ↦ hi (e ▸ k.isLt : head r i)
  have hv : pderiv (i,j) (minor n r) = 0 := by
    rw [minor_eq h,partial_det _ (initial h) 0 (fun k l ↦ entry_zero i j _ _ (hn k) (hn l)),mul_zero,
      trace_zero]
  exact ⟨hv,hv⟩

def value (ι : Type) (u : ι × ι) : ℂ := if u.1 = u.2 then 1 else 0

theorem value_entry {ι : Type} (i j : ι) :
    eval (value ι) (entry i j) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · simp [he,entry_diag,value]
  simp [entry,value,he,Ne.symm he]

theorem minor_ne (h : r ≤ n) : minor n r ≠ 0 := by
  have hm : (eval (value (Fin n))).mapMatrix (initial h) = 1 := by
    ext i j
    change eval _ (entry _ _) = _
    simp [value_entry,Matrix.one_apply]
  intro e
  apply_fun eval (value (Fin n)) at e
  rw [minor_eq h,RingHom.map_det,hm,Matrix.det_one,map_zero] at e
  exact one_ne_zero e

end BMSZ.Theory.SiegelJacobi
