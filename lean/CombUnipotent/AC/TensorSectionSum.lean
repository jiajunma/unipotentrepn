import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.Defs

/-! # Finite section sums and their single terms -/

namespace BMSZ.AC.TensorSymbol
open scoped Classical

theorem finite_terms {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (p : ℕ → X →ₗ[R] Y) (z : ℕ → X) (hz : ∃ N, ∀ i ≥ N, z i = 0) :
  Function.HasFiniteSupport (fun i ↦ p i (z i)) :=
  by
    obtain ⟨N, hN⟩ := hz
    refine (Finset.range N).finite_toSet.subset fun i hi ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hi (show p i (z i) = 0 by rw [hN i (le_of_not_gt h), map_zero])

theorem pure_value {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (p : ℕ → X →ₗ[R] Y) (n : ℕ) (x : X) :
  (∑ᶠ i, p i (if i = n then x else 0)) = p n x :=
  by
    rw [finsum_eq_single _ n]
    · rw [if_pos rfl]
    · intro i hi
      rw [if_neg hi, map_zero]

end BMSZ.AC.TensorSymbol
