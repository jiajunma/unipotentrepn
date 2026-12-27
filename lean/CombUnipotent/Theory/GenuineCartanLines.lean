import CombUnipotent.Theory.GenuineCartanWeyl

/-! # The real split eigenlines and the diagonal centralizer -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (Coord symplectic)
open scoped ComplexConjugate
variable {n : ℕ}

def first (i : Fin n) : Plane n := (Pi.single i 1,0)
def second (i : Fin n) : Plane n := (0,Pi.single i 1)

def two : ℝˣ := Units.mk0 2 (by norm_num)
def test (i : Fin n) : Torus n := Pi.mulSingle i two

theorem scale_first (i : Fin n) : scale (test i) (first i) = (2 : ℂ) • first i := by
  ext j <;> by_cases hj : j = i <;> simp [test,first,scale,hj,two]

theorem scale_second (i : Fin n) : scale (test i) (second i) = (2 : ℂ)⁻¹ • second i := by
  ext j <;> by_cases hj : j = i <;> simp [test,second,scale,hj,two]

theorem eigen_first {i : Fin n} {v : Plane n} (h : scale (test i) v = (2 : ℂ) • v) :
    v = (v.1 i) • first i := by
  apply Prod.ext
  · funext j
    by_cases hj : j = i
    · simp [first,hj]
    have he := congrArg (fun x ↦ x.1 j) h
    simp [test,scale,hj] at he
    simp [first,hj]
    linear_combination -he
  funext j
  have he := congrArg (fun x ↦ x.2 j) h
  simp [first]
  by_cases hj : j = i
  · subst j
    norm_num [test,scale,two] at he
    exact he
  simp [test,scale,hj] at he
  linear_combination -he

theorem eigen_second {i : Fin n} {v : Plane n} (h : scale (test i) v = (2 : ℂ)⁻¹ • v) :
    v = (v.2 i) • second i := by
  apply Prod.ext
  · funext j
    have he := congrArg (fun x ↦ x.1 j) h
    simp [second]
    by_cases hj : j = i
    · subst j
      norm_num [test,scale,two] at he
      exact he
    simp [test,scale,hj] at he
    linear_combination 2 * he
  funext j
  by_cases hj : j = i
  · simp [second,hj]
  have he := congrArg (fun x ↦ x.2 j) h
  simp [test,scale,hj] at he
  simp [second,hj]
  linear_combination 2 * he

theorem determined {f g : Plane n ≃ₗ[ℂ] Plane n}
    (h₁ : ∀ i, f (first i) = g (first i)) (h₂ : ∀ i, f (second i) = g (second i)) : f = g := by
  have hx : f.toLinearMap.comp (LinearMap.inl ℂ _ _) =
      g.toLinearMap.comp (LinearMap.inl ℂ _ _) :=
    (Pi.basisFun ℂ (Fin n)).ext fun i ↦ by rw [Pi.basisFun_apply]; exact h₁ _
  have hy : f.toLinearMap.comp (LinearMap.inr ℂ _ _) =
      g.toLinearMap.comp (LinearMap.inr ℂ _ _) :=
    (Pi.basisFun ℂ (Fin n)).ext fun i ↦ by rw [Pi.basisFun_apply]; exact h₂ _
  apply LinearEquiv.ext
  rintro ⟨x,y⟩
  rw [show (x,y) = (x,0) + ((0 : Coord n),y) by simp,map_add,map_add]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun hx x) (LinearMap.congr_fun hy y)

theorem first_axis (a : Torus n) (i : Fin n) :
    (axis n a).val (first i) = ((a i).val : ℂ) • first i := by
  change scale a (first i) = _
  ext j <;> by_cases hj : j = i <;> simp [first,scale,hj]

theorem second_axis (a : Torus n) (i : Fin n) :
    (axis n a).val (second i) = ((a i).val : ℂ)⁻¹ • second i := by
  change scale a (second i) = _
  ext j <;> by_cases hj : j = i <;> simp [second,scale,hj]

end BMSZ.Theory.GenuineCartan
