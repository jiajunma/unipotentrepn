import CombUnipotent.Howe.WeylEuler

/-!
# Separation by the highest commutators

In a finite-dimensional nondegenerate symplectic space an operator
of degree at most n + 1 has degree at most n precisely when all its
diagonal commutators of order n + 1 vanish. In degree zero the argument
uses the scalar filtration piece and works also for the zero space.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

variable [FiniteDimensional ℂ E] (hB : B.Nondegenerate)

include hB in
theorem drop (h : u ∈ a.piece (n+1)) (hz : ∀ x, (a.delta x ^ (n+1)) u = 0) :
    u ∈ a.piece n := by
  let b := Module.finBasis ℂ E
  have he : a.euler b hB u ∈ a.piece n := by
    induction n generalizing u with
    | zero =>
      have hh (x : E) : a.delta x u = 0 := by simpa using hz x
      simp [euler,hh]
    | succ n ih =>
      refine Submodule.sum_mem _ fun i _ ↦ a.left _ ?_
      have hl := a.lower (dualLetter b hB i) h
      have hx := ih hl (a.mixed_zero hz _)
      have hd := a.defect b hB hl
      have hc : (↑(n+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      apply ((a.piece n).smul_mem_iff hc).mp
      simpa only [sub_sub_cancel] using Submodule.sub_mem _ hx hd
  have hc : (↑(n+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply ((a.piece n).smul_mem_iff hc).mp
  simpa only [sub_sub_cancel] using Submodule.sub_mem _ he (a.defect b hB h)

include hB in
theorem drop_iff (h : u ∈ a.piece (n+1)) :
    u ∈ a.piece n ↔ ∀ x, (a.delta x ^ (n+1)) u = 0 :=
  ⟨fun hu x ↦ a.vanish x hu,a.drop hB h⟩

omit [FiniteDimensional ℂ E] in
theorem leading (x : E) (hu : u ∈ a.piece n) : (a.delta x ^ n) u ∈ a.piece 0 := by
  induction n generalizing u with
  | zero => rw [pow_zero];exact hu
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp]
    exact ih (a.lower x hu)

theorem centralizer_scalar (hu : u ∈ a.algebra) (h : ∀ x, Commute (a.gen x) u)
    (hb : B.Nondegenerate) : ∃ c : ℂ, c • (1 : D) = u := by
  obtain ⟨k,hk⟩ := a.finite_degree hu
  induction k with
  | zero => exact a.constant hk
  | succ k ih =>
    refine ih (a.drop hb hk ?_)
    intro x
    rw [pow_succ,mul_apply_eq_comp,a.delta_apply,(h x).eq,sub_self,map_zero]

end CCR
end BMSZ.Howe
