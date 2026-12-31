import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Algebra.Tower

/-! # Generators of a point fibre
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] (x : B →ₐ[k] k)
    {M : Type} [AddCommGroup M] [Module B M]

theorem point_finite [Module.Finite B M]
    {N : Type} [AddCommGroup N] [Module k N] (f : M →+ N)
    (hf : Function.Surjective f) (h : ∀ (b : B) (m : M), f (b • m) = x b • f m) :
  Module.Finite k N := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := M)
  refine ⟨?_⟩
  refine ⟨s.image f, ?_⟩
  apply le_antisymm le_top
  intro n _
  obtain ⟨m, rfl⟩ := hf n
  have hm : m ∈ Submodule.span B (↑s : Set M) := by
    rw [hs]
    simp
  refine Submodule.span_induction (motive := fun y _ => f y ∈ Submodule.span k (↑(s.image f) : Set N))
    ?_ ?_ ?_ ?_ hm
  · intro y hy
    apply Submodule.subset_span
    exact Finset.mem_image_of_mem f hy
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  · intro b y _ hy
    rw [h b y]
    exact Submodule.smul_mem _ (x b) hy

end BMSZ.AC.Orbit
