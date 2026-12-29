import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite generation under a change of the ambient operator algebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k A : Type} [Field k] [Ring A] [Algebra k A] (S : Subalgebra k A)

theorem restricted_finite (T : Subalgebra k S) (U : Subalgebra k A)
    (h : T.map S.val = U) {M : Type} [AddCommGroup M] [Module A M] [Module.Finite U M] :
  Module.Finite T M := by
  have hU : (⊤ : Submodule U M).FG := Module.Finite.fg_top
  obtain ⟨F, hF⟩ := hU
  constructor
  refine ⟨F, ?_⟩
  refine le_antisymm le_top ?_
  intro x htop
  clear htop
  have hx : x ∈ Submodule.span U (↑F : Set M) := by
    rw [hF]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
      exact Submodule.subset_span hx
  | zero =>
      exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
      exact Submodule.add_mem _ ihx ihy
  | smul u x hx ih =>
      have hu : u.val ∈ T.map S.val := by
        rw [h]
        exact u.property
      rw [Subalgebra.mem_map] at hu
      obtain ⟨a, ha, hau⟩ := hu
      have heq : u • x = (⟨a, ha⟩ : T) • x := by
        change u.val • x = (S.val a) • x
        rw [hau]
      rw [heq]
      exact Submodule.smul_mem _ _ ih

end BMSZ.AC.Rees
