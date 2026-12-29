import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Lattice

/-! # Section maps vanishing below each weight -/

namespace BMSZ.AC.TensorSymbol
open scoped Classical

theorem lower_value {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (p : ℕ → X →ₗ[R] Y)
    (F : ℕ → Submodule R X) (h₀ : F 0 = ⊥)
    (hp : ∀ i x, x ∈ F i → p (i+1) x = 0)
    (z : ℕ → X) (hz : z 0 ∈ F 0) (hl : ∀ i, z (i+1) ∈ F i) :
  (∑ᶠ i, p i (z i)) = 0 :=
  by
    have h : ∀ i, p i (z i) = 0 := by
      intro i
      cases i with
      | zero =>
        rw [h₀, Submodule.mem_bot] at hz
        rw [hz, map_zero]
      | succ i =>
        exact hp i _ (hl i)
    simp only [h, finsum_zero]

end BMSZ.AC.TensorSymbol
