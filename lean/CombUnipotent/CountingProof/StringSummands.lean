import CombUnipotent.CountingProof.StringIrreducible

/-! # The summands of an arbitrary decomposition into strings

A simple submodule projecting nontrivially onto a row has its
dimension. Conversely every row inclusion lands in the sum of
simple submodules of the corresponding dimension parity.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable {xs : DualPart} (A : Triple V) (u : V ≃ₗ[ℂ] Strings xs)

/-- Projection and inclusion for the actual space, using the chosen intertwiner. -/
def rowProjection (j : Fin xs.length) : V →ₗ[ℂ] (Fin (xs.get j) → ℂ) :=
  (proj j).comp u.toLinearMap

def rowInclusion (j : Fin xs.length) : (Fin (xs.get j) → ℂ) →ₗ[ℂ] V :=
  u.symm.toLinearMap.comp (single ℂ (fun k : Fin xs.length ↦ Fin (xs.get k) → ℂ) j)

theorem rowInclusion_injective (j : Fin xs.length) : Function.Injective (rowInclusion u j) := by
  intro v w h
  have he : (Pi.single j v : Strings xs) = Pi.single j w :=
    u.symm.injective h
  simpa using congrFun he j

theorem sum_rowInclusion (x : V) :
    ∑ j, rowInclusion u j (u x j) = x := by
  apply u.injective
  rw [map_sum]
  simp only [rowInclusion, comp_apply, LinearEquiv.coe_coe, u.apply_symm_apply, single_apply]
  exact LinearMap.sum_single_apply _ _

variable (h : Intertwines A (strings xs) u.toLinearMap)
include h

theorem projection_intertwines (j : Fin xs.length) :
    Intertwines A (rowTriple (xs.get j)) (rowProjection u j) :=
  ⟨fun x ↦ congrFun (h.raise x) j, fun x ↦ congrFun (h.lower x) j⟩

theorem inclusion_intertwines (j : Fin xs.length) :
    Intertwines (rowTriple (xs.get j)) A (rowInclusion u j) := by
  have hu (x) : u (rowInclusion u j x) = Pi.single j x := u.apply_symm_apply _
  constructor
  · intro x
    apply u.injective
    have he : (strings xs).E (u (rowInclusion u j x)) = u (A.E (rowInclusion u j x)) :=
      h.raise _
    rw [← he, hu, hu]
    funext k
    change (rowTriple (xs.get k)).E ((Pi.single j x : Strings xs) k) = _
    by_cases hk : k = j
    · subst k
      simp
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, map_zero]
  · intro x
    apply u.injective
    have hf : (strings xs).F (u (rowInclusion u j x)) = u (A.F (rowInclusion u j x)) :=
      h.lower _
    rw [← hf, hu, hu]
    funext k
    change (rowTriple (xs.get k)).F ((Pi.single j x : Strings xs) k) = _
    by_cases hk : k = j
    · subst k
      simp
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, map_zero]

theorem simple_projection {U : Submodule ℂ V} (hs : Simple A U) {x : V}
    (hx : x ∈ U) (j : Fin xs.length) (hz : u x j ≠ 0) : finrank ℂ U = xs.get j := by
  have hj : 0 < xs.get j := by
    by_contra! ht
    exact hz (funext fun i ↦ (Nat.not_lt_of_ge (ht.trans (Nat.zero_le _)) i.isLt).elim)
  have hp := (projection_intertwines A u h j).bijective_restriction hs (simple_row hj) hx hz
  exact (LinearEquiv.ofBijective _ hp).finrank_eq.trans (by simp)

theorem rowInclusion_mem (j : Fin xs.length) (hj : 0 < xs.get j) (v : Fin (xs.get j) → ℂ) :
    rowInclusion u j v ∈ paritySum A (xs.get j % 2) := by
  have hi := rowInclusion_injective u j
  have hs := (inclusion_intertwines A u h j).simple_range hi (simple_row hj)
  have hd : finrank ℂ (range (rowInclusion u j)) = xs.get j :=
    (finrank_range_of_inj hi).trans (by simp)
  have incl : range (rowInclusion u j) ≤ paritySum A (xs.get j % 2) := by
    unfold paritySum
    exact le_iSup_of_le _ (le_iSup_of_le hs (le_iSup_of_le (congrArg (· % 2) hd) le_rfl))
  exact incl (mem_range_self _ _)

end BMSZ.Counting.Neutral
