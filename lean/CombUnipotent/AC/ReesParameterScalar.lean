import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Parameter polynomials act by scalars at the origin
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem parameter_scalar {B : Type} [Ring B] [Algebra ℂ B] [Module B X] [IsScalarTower ℂ B X]
    (q : X →ₗ[ℂ] Y) (a b : B)
    (ha : ∀ x, q (a • x) = 0) (hb : ∀ x, q (b • x) = 0)
    (r : B) (hr : r ∈ Algebra.adjoin ℂ ({a,b} : Set B)) :
  ∃ c : ℂ, ∀ x, q (r • x) = c • q x := by
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with h | h
    · subst r
      exact ⟨0, fun x => by simpa using ha x⟩
    · subst r
      exact ⟨0, fun x => by simpa using hb x⟩
  | algebraMap z =>
    refine ⟨z, fun x => ?_⟩
    rw [IsScalarTower.algebraMap_smul]
    exact map_smul q z x
  | add r s _ _ h k =>
    rcases h with ⟨c, hc⟩
    rcases k with ⟨d, hd⟩
    refine ⟨c + d, fun x => ?_⟩
    calc
      q ((r + s) • x) = q (r • x + s • x) := by rw [add_smul]
      _ = q (r • x) + q (s • x) := map_add q (r • x) (s • x)
      _ = c • q x + d • q x := by rw [hc x, hd x]
      _ = (c + d) • q x := by rw [add_smul]
  | mul r s _ _ h k =>
    rcases h with ⟨c, hc⟩
    rcases k with ⟨d, hd⟩
    refine ⟨c * d, fun x => ?_⟩
    calc
      q ((r * s) • x) = q (r • (s • x)) := by rw [mul_smul]
      _ = c • q (s • x) := hc (s • x)
      _ = c • (d • q x) := by rw [hd x]
      _ = (c * d) • q x := by rw [mul_smul]

end BMSZ.AC.Rees
