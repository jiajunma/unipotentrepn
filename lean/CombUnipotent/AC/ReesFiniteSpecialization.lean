import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Specialization of a finite module of compact types
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem finite_specializations {B : Type} [Ring B] [Module B X]
    (q : X →ₗ[ℂ] Y)
    (hc : ∀ r : B, ∃ c : ℂ, ∀ x, q (r • x) = c • q x)
    (S : Submodule B X) (h : S.FG) :
  ∃ U : Submodule ℂ Y, FiniteDimensional ℂ U ∧ ∀ x ∈ S, q x ∈ U := by
  obtain ⟨t, ht⟩ := h
  subst S
  refine ⟨Submodule.span ℂ (q '' (t : Set X)), Module.Finite.span_of_finite ℂ (t.finite_toSet.image q), ?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact Submodule.subset_span (Set.mem_image_of_mem q hx)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul r x hx ih =>
    obtain ⟨c, hc'⟩ := hc r
    rw [hc' x]
    exact Submodule.smul_mem _ c ih

end BMSZ.AC.Rees
