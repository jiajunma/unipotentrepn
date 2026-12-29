import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A finite coordinate module containing all translates of finitely many vectors
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem bound_translates {k B G M : Type} [Field k] [CommRing B] [Algebra k B]
    [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
    (v : G → M → M) (h : ∀ x, ∃ U : Submodule k M, FiniteDimensional k U ∧ ∀ g, v g x ∈ U)
    (T : Finset M) :
  ∃ S : Submodule B M, S.FG ∧ ∀ g, ∀ x ∈ T, v g x ∈ S := by
  choose U hU hv using h
  refine ⟨⨆ x ∈ T, Submodule.span B (U x : Set M), ?_, ?_⟩
  · apply Submodule.fg_biSup
    intro x _
    exact (Module.Finite.iff_fg.mp (hU x)).span (A := B)
  · intro g x hx
    exact (le_iSup_of_le x (le_iSup_of_le hx le_rfl) :
      Submodule.span B (U x : Set M) ≤
        ⨆ y ∈ T, Submodule.span B (U y : Set M))
      (Submodule.subset_span (hv x g))

end BMSZ.AC.Rees
