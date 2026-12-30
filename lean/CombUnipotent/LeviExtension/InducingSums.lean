import CombUnipotent.LeviExtension.ColumnExtraction

/-! # Clearing a finite family of Laurent coefficients with one power -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y X : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [AddCommGroup X] [Module ℂ X] {P : Submodule Plane Y}
    {e : Y →ₗ[ℂ] (ℤ → X)} (ht : ∀ y i, e (t • y) i = e y (i-1))

include ht in
theorem shift_power (y : Y) (n : ℕ) (i : ℤ) :
    e (t ^ n • y) i = e y (i-n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,ht,ih,show i-1-n = i-(↑(n+1 : ℕ) : ℤ) by omega]

include ht in
/-- The exponents of the separate lifts may depend on the individual summands. -/
theorem clear_sum {J : Type} (S : Finset J) (z : J → ℤ → X)
    (h : ∀ j ∈ S, ∃ (n : ℕ) (y : Y), y ∈ P ∧ ∀ i : ℤ, e y i = z j (i-n)) :
    ∃ (n : ℕ) (y : Y), y ∈ P ∧ ∀ i : ℤ, e y i = ∑ j ∈ S, z j (i-n) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,P.zero_mem,fun i ↦ by simp⟩
  | @insert j S hj ih =>
    obtain ⟨n,y,hy,he⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨m,x,hx,hf⟩ := ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
    refine ⟨m+n,t ^ m • y + t ^ n • x,P.add_mem (P.smul_mem _ hy) (P.smul_mem _ hx),?_⟩
    intro i
    rw [map_add,Pi.add_apply,shift_power ht,shift_power ht,he,hf,Finset.sum_insert hj,
      show i-m-n = i-(↑(m+n) : ℤ) by omega,show i-n-m = i-(↑(m+n) : ℤ) by omega]

include ht in
/-- It suffices to lift each coefficient individually, in any degree. -/
theorem clear_finite
    (h : ∀ (x : X) (d : ℤ), ∃ (n : ℕ) (y : Y), y ∈ P ∧
      ∀ i : ℤ, e y i = if i-n = d then x else 0)
    (z : ℤ → X) (hz : (Function.support z).Finite) :
    ∃ (n : ℕ) (y : Y), y ∈ P ∧ ∀ i : ℤ, e y i = z (i-n) := by
  classical
  obtain ⟨n,y,hy,he⟩ := clear_sum (P := P) ht hz.toFinset
    (fun d i ↦ if i = d then z d else 0) (fun d _ ↦ h (z d) d)
  refine ⟨n,y,hy,fun i ↦ ?_⟩
  rw [he,Finset.sum_ite_eq]
  split
  · rfl
  · rename_i hn
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hn
    exact hn.symm

end BMSZ.Theory.LeviExtension.CompactLift
