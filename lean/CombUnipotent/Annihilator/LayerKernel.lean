import CombUnipotent.Cartans.RealParameterComposition
import CombUnipotent.Annihilator.HighestWeight
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Kernels of equivariant quotients
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R} {U V : Submodule ℂ M.V}

theorem kernel_stable (f : Factor M N U V) (h : U ≤ V) :
  ∀ a, ∀ v ∈ U, M.d a v ∈ U := by
  intro a v hv
  let w : V := ⟨v, h hv⟩
  have hw : f.q w = 0 := (f.kernel w).mpr hv
  apply (f.kernel ⟨M.d a w, f.stable a w⟩).mp
  rw [f.action, hw, map_zero]

theorem proper (f : Factor M N U V) (h : Nontrivial N.V) :
  ¬ V ≤ U := by
  intro hVU
  obtain ⟨y, hy⟩ := exists_ne (0 : N.V)
  obtain ⟨v, hv⟩ := f.surj y
  apply hy
  rw [← hv]
  exact (f.kernel v).mpr (hVU v.property)

end BMSZ.Counting.Continuation.AV.Composition
