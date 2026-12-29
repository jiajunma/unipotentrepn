import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A stable coordinate submodule containing operator generators is everything
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem stable_top {R B M : Type} [Ring R] [Ring B]
    [AddCommGroup M] [Module R M] [Module B M]
    (S : Submodule B M) (h : ∀ a : R, ∀ x ∈ S, a • x ∈ S)
    (T : Finset M)
    (ht : Submodule.span R (T : Set M) = ⊤) (hs : ∀ x ∈ T, x ∈ S) :
  S = ⊤ := by
  apply top_unique
  intro x hx'
  clear hx'
  have hx : x ∈ Submodule.span R (T : Set M) := by rw [ht]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx => exact h r x hx

end BMSZ.AC.Rees
