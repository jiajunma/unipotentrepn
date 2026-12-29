import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-! # Tail sums and annihilators in the residual exact sequence -/

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
open scoped Classical

theorem shift_tails (x d : ℕ) (a : List ℕ) (hd : d ≤ x) (n : ℕ) :
    (((x+d) :: (x-d) :: a).drop n).sum ≤ ((x :: x :: a).drop n).sum := by
  cases n with
  | zero =>
      simp only [List.drop_zero, List.sum_cons]
      omega
  | succ n =>
      cases n with
      | zero =>
          simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons]
          omega
      | succ n =>
          have h : (List.drop n a).sum ≤ (List.drop n a).sum := le_rfl
          simpa only [List.drop_succ_cons] using h

theorem shift_strict (x d : ℕ) (a : List ℕ) (hd : 0 < d) (hx : d ≤ x) :
    (((x+d) :: (x-d) :: a).drop 1).sum < ((x :: x :: a).drop 1).sum := by
  change x - d + a.sum < x + a.sum
  omega

theorem extension_exponent {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {L N : Type} [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]
    (i : L →ₗ[R] M) (p : M →ₗ[R] N)
    (h : LinearMap.ker p ≤ LinearMap.range i)
    (I : Ideal R) (a b : ℕ) (hL : I ^ a ≤ Module.annihilator R L)
    (hN : I ^ b ≤ Module.annihilator R N) :
    I ^ (a+b) ≤ Module.annihilator R M := by
  rw [pow_add]
  apply Ideal.mul_le.mpr
  intro r hr s hs
  apply Module.mem_annihilator.mpr
  intro z
  have h' : s • z ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker, map_smul]
    exact Module.mem_annihilator.mp (hN hs) (p z)
  obtain ⟨x, hx⟩ := h h'
  rw [mul_smul, ← hx, ← map_smul, Module.mem_annihilator.mp (hL hr) x, map_zero]

theorem common_exponent {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
    {V : ι → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)]
    (e : M →ₗ[R] (∀ j, V j)) (he : Function.Injective e) (I : Ideal R)
    (h : ∀ j, ∃ a : ℕ, I ^ a ≤ Module.annihilator R (V j)) :
    ∃ n : ℕ, I ^ n ≤ Module.annihilator R M := by
  choose a ha using h
  obtain ⟨n, hn⟩ := (Set.finite_range a).bddAbove
  refine ⟨n, ?_⟩
  intro r hr
  apply Module.mem_annihilator.mpr
  intro x
  apply he
  funext j
  rw [map_smul, map_zero, Pi.smul_apply]
  have hle : I ^ n ≤ I ^ (a j) := Ideal.pow_le_pow_right (hn (Set.mem_range_self j))
  exact Module.mem_annihilator.mp (ha j (hle hr)) (e x j)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
