import CombUnipotent.Analysis.IntegralMarkOrbitStrings

/-! # Exact range test at the endpoints of a graded string family -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

variable {l : ℕ} (A : StringFamily C l)

omit [FiniteDimensional ℂ V]

theorem high_zero (u : Fin (n+1) → V) (k : ℕ) (i : Fin (n+1)) (h : n < k+i.val) :
    (shift n ^ k) u i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    cases i using Fin.lastCases with
    | last => rw [last]
    | cast i => rw [StringSpace.cast]; exact ih i.succ (by simp only [Fin.val_castSucc,Fin.val_succ] at *; omega)

theorem ker_slot (u : Fin (n+1) → V) (h : shift n u = 0) : u = slot 0 (u 0) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [slot]
  | succ i =>
    have hh := congrFun h i.castSucc
    rw [StringSpace.cast] at hh
    simp [slot,hh]

theorem at_row (v : A.module) (k : ℕ) (i : Fin l) :
    (A.X^k) v i = (shift i.val^k) (v i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ' (shift i.val),mul_apply_eq_comp,mul_apply_eq_comp,
      StringFamily.X,OrthogonalFamily.sum_apply]
    exact congrArg (shift i.val) ih

theorem row_vanish {v : A.module} (h : v ∈ range (A.X ^ n)) (i : Fin l) (hi : i.val < n) :
    v i = 0 := by
  obtain ⟨w,rfl⟩ := h
  rw [at_row]
  exact funext fun j ↦ high_zero _ _ _ (by omega)

theorem row_range {v : A.module} (hv : A.X v = 0)
    (h : ∀ i : Fin l, i.val < n → v i = 0) : v ∈ range (A.X ^ n) := by
  refine ⟨fun i ↦ if hi : n ≤ i.val then slot (⟨n,by omega⟩ : Fin (i.val+1)) (v i 0)
    else 0,funext fun i ↦ ?_⟩
  rw [at_row]
  split
  · rename_i hi
    rw [endpoint (v i 0) n hi]
    exact (ker_slot _ (congrFun hv i)).symm
  · rename_i hi
    exact (map_zero _).trans (h i (by omega)).symm

theorem row_next {v : A.module} (hv : A.X v = 0) (i : Fin l)
    (h : v ∈ range (A.X ^ i.val)) :
    v i 0 = 0 ↔ v ∈ range (A.X ^ (i.val+1)) := by
  constructor
  · intro hz
    refine row_range A hv fun j hj ↦ ?_
    by_cases he : j = i
    · subst j
      rw [ker_slot (v i) (congrFun hv i),hz,map_zero]
    exact row_vanish A h j (by omega)
  intro h'
  rw [row_vanish A h' i (by omega)]
  rfl

def unitRow (i : Fin l) (z : (A.M i).V) : A.module := Pi.single i (slot 0 z)

theorem unitRow_at (i : Fin l) (z : (A.M i).V) : unitRow A i z i 0 = z := by
  simp [unitRow,slot]

theorem unitRow_mem (i : Fin l) (z : (A.M i).V) (hz : (A.M i).space.S z = a • z) :
    A.X (unitRow A i z) = 0 ∧ grading A (unitRow A i z) = a • unitRow A i z ∧
    unitRow A i z ∈ range (A.X ^ i.val) := by
  have hx : A.X (unitRow A i z) = 0 := by
    rw [StringFamily.X,unitRow,sum_single,StringSpace.first,Pi.single_zero]
  refine ⟨hx,?_,row_range A hx fun j hj ↦ Pi.single_eq_of_ne (by omega : j ≠ i) _⟩
  ext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = 0
    · subst k
      simp [grading,OrthogonalFamily.sum_apply,unitRow,diag_eval,slot,hz]
    simp [grading,OrthogonalFamily.sum_apply,unitRow,diag_eval,slot,hk]
  simp [grading,OrthogonalFamily.sum_apply,unitRow,Pi.single_eq_of_ne hj]

end BMSZ.ClassicalSpace.PolarOrbit.Graded
