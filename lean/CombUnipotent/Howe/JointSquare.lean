import CombUnipotent.Howe.JointChanges

/-!
# Restricting a triangular matrix to an initial square

Let the row and column matrices have arbitrary sizes.
The initial square is preserved under a strictly upper triangular
change of either index, including when its size is zero.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
variable {m k l : ℕ} (r : l ≤ m) (c : l ≤ k)

def square (i j : Fin l) := (Fin.castLE r i,Fin.castLE c j)

theorem square_injective : Function.Injective (Function.uncurry (square r c)) := by
  intro x y h
  change square r c x.1 x.2 = square r c y.1 y.2 at h
  apply Prod.ext
  · exact Fin.ext (congrArg (fun t ↦ (t.1 : Fin m).val) h)
  · exact Fin.ext (congrArg (fun t ↦ (t.2 : Fin k).val) h)

def Upper (A : Fin m → Fin m → ℂ) : Prop := ∀ i j, j ≤ i → A i j = 0
def Lower (A : Fin m → Fin m → ℂ) : Prop := ∀ i j, i ≤ j → A i j = 0
def Toral (A : Fin m → Fin m → ℂ) : Prop := ∀ i j, i ≠ j → A i j = 0

variable {A : Fin m → Fin m → ℂ}

theorem Lower.opposite_upper (h : Lower A) : Upper (opposite A) := by
  intro i j e
  rw [opposite,h j i e,map_zero]

theorem Upper.restrict (h : Upper A) (i j : Fin l) (e : j ≤ i) :
    A (Fin.castLE r i) (Fin.castLE r j) = 0 := h _ _ e

theorem Upper.column (h : Upper A) (i : Fin l) (t : Fin m) :
    (∑ a, if Fin.castLE r a = t then A (Fin.castLE r a) (Fin.castLE r i) else 0) =
      A t (Fin.castLE r i) := by
  by_cases ht : t.val < l
  · let j : Fin l := ⟨t.val,ht⟩
    have hj : Fin.castLE r j = t := Fin.ext rfl
    rw [sum_eq_single j]
    · simp [hj]
    · intro a _ ha
      exact ite_eq_right fun e ↦ ha (Fin.ext (congrArg (@Fin.val m) (e.trans hj.symm)))
    simp
  have he : Fin.castLE r i ≤ t := show i.val ≤ t.val by omega
  rw [h _ _ he]
  apply sum_eq_zero
  intro j _
  have hj : Fin.castLE r j ≠ t := fun e ↦ ht (e ▸ (show (Fin.castLE r j).val < l from j.isLt))
  rw [ite_eq_right hj]

def rows (A : Fin m → Fin m → ℂ) (i j : Fin m × Fin k) :=
  A i.1 j.1 * if i.2 = j.2 then 1 else 0

def cols (B : Fin k → Fin k → ℂ) (i j : Fin m × Fin k) :=
  (if i.1 = j.1 then 1 else 0) * B i.2 j.2

theorem Upper.rows_strict (h : Upper A) : Strict (square r c) (rows A) := by
  refine ⟨fun i j ↦ A (Fin.castLE r i) (Fin.castLE r j),0,h.restrict r,
    fun _ _ _ ↦ rfl,?_⟩
  rintro i j ⟨a,b⟩
  by_cases hb : Fin.castLE c j = b
  · simp [rows,square,hb,h.column r]
  simp [rows,square,hb,Ne.symm hb]

theorem Upper.cols_strict {B : Fin k → Fin k → ℂ} (h : Upper B) :
    Strict (square r c) (cols B) := by
  refine ⟨0,fun i j ↦ B (Fin.castLE c i) (Fin.castLE c j),
    fun _ _ _ ↦ rfl,h.restrict c,?_⟩
  rintro i j ⟨a,b⟩
  by_cases ha : Fin.castLE r i = a
  · simp [cols,square,ha,h.column c]
  simp [cols,square,ha,Ne.symm ha]

end BMSZ.Howe.JointTest
