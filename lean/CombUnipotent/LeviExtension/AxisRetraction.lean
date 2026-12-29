import CombUnipotent.LeviExtension.ColumnExtraction

/-! # Substitution on the two coordinate lines, with their unit points -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns
open MvPolynomial

def project (u : Plane) (p : Fin 2 → ℂ) : Plane →ₐ[ℂ] Plane :=
  aeval (u • ((C : ℂ →+* Plane) ∘ p))

/-- The coordinate u survives on the line v = 0. -/
structure Coordinates (u v : Plane) (p : Fin 2 → ℂ) : Prop where
  value : eval p u = 1
  zero : eval p v = 0
  fixed : project u p u = u
  remainder : ∀ i, v ∣ X i - u * C (p i)

theorem symbol_coordinates : Coordinates s t ![0,1] := by
  refine ⟨by simp [s],by simp [t],by simp [project,s],?_⟩
  intro i
  fin_cases i <;> simp [s,t]

theorem inducing_coordinates : Coordinates t s ![1,0] := by
  refine ⟨by simp [t],by simp [s],by simp [project,t],?_⟩
  intro i
  fin_cases i <;> simp [s,t]

variable {u v : Plane} {p : Fin 2 → ℂ}

theorem Coordinates.nonzero (h : Coordinates u v p) : u ≠ 0 := by
  intro hz
  have e := h.value
  rw [hz,map_zero] at e
  exact zero_ne_one e

theorem Coordinates.divides (h : Coordinates u v p) (F : Plane) :
    v ∣ F - project u p F := by
  have he : v ∣ aeval X F - project u p F :=
    dvd_aeval_sub_of_forall_dvd_sub F h.remainder
  rwa [aeval_X_left_apply] at he

theorem project_homogeneous (u : Plane) (p : Fin 2 → ℂ) {F : Plane} {d : ℕ}
    (h : F.IsHomogeneous d) : project u p F = u ^ d * C (eval p F) := by
  have he := (h.map (C : ℂ →+* Plane)).eval_smul u ((C : ℂ →+* Plane) ∘ p)
  rw [eval_map,eval_map,← eval₂_comp] at he
  exact he

theorem project_component (u : Plane) (p : Fin 2 → ℂ) (a k : ℕ) (F : Plane) :
    u ^ a * project u p (component a k F) = u ^ k * C (eval p (component a k F)) := by
  by_cases h : a ≤ k
  · rw [component,ite_eq_left h,project_homogeneous u p (homogeneousComponent_isHomogeneous _ _),
      ← mul_assoc,← pow_add,Nat.add_sub_of_le h]
  · simp [component,h]

end BMSZ.Theory.LeviExtension.Columns
