import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The coordinate span of a stable set is stable
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k B R G M : Type} [Field k] [CommRing B] [Algebra k B]
    [Ring R] [Algebra k R] [Group G] [AddCommGroup M] [Module R M] [Module B M]
    (ι : B →ₐ[k] R) (u : G →* Rˣ) (hb : ∀ b x, ι b • (x : M) = b • x)

include hb in
theorem span_stable (hn : ∀ g b, ∃ c, (u g : R) * ι b = ι c * (u g : R)) (T : Set M)
    (hT : ∀ g, ∀ x ∈ T, (u g : R) • x ∈ T) (g : G) (x : M)
    (hx : x ∈ Submodule.span B T) :
  (u g : R) • x ∈ Submodule.span B T := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      exact Submodule.subset_span (hT g y hy)
  | zero =>
      simp
  | add x y _ _ hx hy =>
      rw [smul_add]
      exact Submodule.add_mem _ hx hy
  | smul b y _ hy =>
      obtain ⟨c, he⟩ := hn g b
      rw [← hb b, ← mul_smul, he, mul_smul, hb c]
      exact Submodule.smul_mem _ c hy

end BMSZ.AC.Rees
