import CombUnipotent.Howe.JointSquare

/-!
# Adjoint and diagonal changes of the two indices

Taking the Fischer adjoint acts on the changing index alone.
A diagonal change restricts to its first entries.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
variable {m k l : ℕ} (r : l ≤ m) (c : l ≤ k)

variable {A : Fin m → Fin m → ℂ} {B : Fin k → Fin k → ℂ}

theorem opposite_rows (A : Fin m → Fin m → ℂ) :
    opposite (rows (k := k) A) = rows (opposite A) := by
  funext i j
  by_cases h : i.2 = j.2
  · simp [opposite,rows,h]
  simp [opposite,rows,h,Ne.symm h]

theorem opposite_cols (B : Fin k → Fin k → ℂ) :
    opposite (cols (m := m) B) = cols (opposite B) := by
  funext i j
  by_cases h : i.1 = j.1
  · simp [opposite,cols,h]
  simp [opposite,cols,h,Ne.symm h]

theorem Toral.rows_scale (h : Toral A) :
    Scales (square r c) (rows A) (fun i ↦ A (Fin.castLE r i) (Fin.castLE r i)) 0 := by
  rintro i j ⟨a,b⟩
  by_cases ha : Fin.castLE r i = a
  · subst a
    by_cases hb : Fin.castLE c j = b
    · simp [square,rows,hb]
    simp [square,rows,hb,Ne.symm hb]
  simp [square,rows,ha,h _ _ (Ne.symm ha)]

theorem Toral.cols_scale (h : Toral B) :
    Scales (square r c) (cols B) 0 (fun i ↦ B (Fin.castLE c i) (Fin.castLE c i)) := by
  rintro i j ⟨a,b⟩
  by_cases hb : Fin.castLE c j = b
  · subst b
    by_cases ha : Fin.castLE r i = a
    · simp [square,cols,ha]
    simp [square,cols,ha,Ne.symm ha]
  simp [square,cols,hb,h _ _ (Ne.symm hb)]

end BMSZ.Howe.JointTest
