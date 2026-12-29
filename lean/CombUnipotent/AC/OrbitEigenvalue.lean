import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # A common direction for two fibre isomorphisms
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

theorem same_direction [IsAlgClosed k] [FiniteDimensional k Y] [Nontrivial Y]
    (f g : X ≃ₗ[k] Y) :
  ∃ (c : k) (x : X), c ≠ 0 ∧ x ≠ 0 ∧ f x = c • g x := by
  obtain ⟨c, h⟩ := Module.End.exists_eigenvalue (f.toLinearMap.comp g.symm.toLinearMap)
  obtain ⟨y, hy⟩ := h.exists_hasEigenvector
  have he : f (g.symm y) = c • y := hy.apply_eq_smul
  have hx : g.symm y ≠ 0 := by
    intro hz
    apply hy.2
    simpa using congrArg g hz
  refine ⟨c, g.symm y, ?_, hx, ?_⟩
  · intro hc
    apply hx
    apply f.injective
    rw [he, hc, zero_smul, map_zero]
  · rw [g.apply_symm_apply]
    exact he

end BMSZ.AC.Orbit
