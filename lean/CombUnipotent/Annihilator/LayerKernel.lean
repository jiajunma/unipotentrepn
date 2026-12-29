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

theorem same_kernel {P : Fibre R} (f : Factor M N U V) (g : Factor M P U V) :
  Equivalent N P := by
  classical
  have h : LinearMap.ker f.q = LinearMap.ker g.q := by
    ext x
    simp only [LinearMap.mem_ker]
    exact (f.kernel x).trans (g.kernel x).symm
  let i := f.q.quotKerEquivOfSurjective f.surj
  let j := g.q.quotKerEquivOfSurjective g.surj
  let e : N.V ≃ₗ[ℂ] P.V :=
    i.symm.trans ((Submodule.quotEquivOfEq _ _ h).trans j)
  have he (y : V) : e (f.q y) = g.q y := by
    change j (Submodule.quotEquivOfEq _ _ h (i.symm (f.q y))) = g.q y
    have hy : f.q y = i (Submodule.Quotient.mk y) := rfl
    rw [hy, i.symm_apply_apply, Submodule.quotEquivOfEq_mk] <;> rfl
  refine ⟨e, ?_⟩
  intro a z
  obtain ⟨y, rfl⟩ := f.surj z
  rw [← f.action a y,
    he (⟨M.d a y, f.stable a y⟩ : V), he y]
  exact g.action a y

end BMSZ.Counting.Continuation.AV.Composition
