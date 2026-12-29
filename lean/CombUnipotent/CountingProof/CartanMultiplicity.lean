import CombUnipotent.CountingProof.DualModels
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Counting repeated diagonal entries

Restriction to a weight fibre gives all its coordinates. Extending
by zero gives the inverse without an ordering of the eigenbasis.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup

open Module
open scoped Classical

theorem diagonal_multiplicity {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype ι] (H : Module.End ℂ V) (b : Basis ι ℂ V) (w : ι → ℤ)
    (hb : ∀ i, H (b i) = (w i : ℂ) • b i) (a : ℤ) :
    finrank ℂ (H.eigenspace (a : ℂ)) = Fintype.card {i // w i = a} := by
  -- Expand an arbitrary vector to compute the action in coordinates.
  have hdiag (x : V) :
      H x = b.equivFun.symm (fun i => (w i : ℂ) * b.equivFun x i) := by
    calc
      H x = H (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
      _ = _ := by
        rw [map_sum, b.equivFun_symm_apply]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [map_smul, hb, smul_smul, mul_comm]
  have hcoord (x : V) (i : ι) :
      b.equivFun (H x) i = (w i : ℂ) * b.equivFun x i := by
    rw [hdiag, LinearEquiv.apply_symm_apply]
  -- Every coordinate outside the chosen weight vanishes on the eigenspace.
  have hzero (x : H.eigenspace (a : ℂ)) (i : ι) (hi : w i ≠ a) :
      b.equivFun (x : V) i = 0 := by
    have hx := hcoord (x : V) i
    rw [Module.End.mem_eigenspace_iff.mp x.property, map_smul,
      Pi.smul_apply, smul_eq_mul] at hx
    have hne : (w i : ℂ) ≠ (a : ℂ) := by exact_mod_cast hi
    exact (mul_eq_zero.mp (show ((w i : ℂ) - (a : ℂ)) * b.equivFun (x : V) i = 0 by
      rw [sub_mul, hx, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  let restrict : H.eigenspace (a : ℂ) →ₗ[ℂ] ({i // w i = a} → ℂ) :=
    { toFun := fun x i => b.equivFun (x : V) i.val
      map_add' := by
        intro x y
        funext i
        change b.equivFun ((x : V) + (y : V)) i.val = _
        rw [map_add]
        rfl
      map_smul' := by
        intro c x
        funext i
        change b.equivFun (c • (x : V)) i.val = _
        rw [map_smul]
        rfl }
  have hinj : Function.Injective restrict := by
    intro x y hxy
    apply Subtype.ext
    apply b.equivFun.injective
    funext i
    by_cases hi : w i = a
    · exact congrFun hxy ⟨i, hi⟩
    · rw [hzero x i hi, hzero y i hi]
  -- Extend a function on the weight fibre by zero and recover its vector.
  have hsurj : Function.Surjective restrict := by
    intro f
    let g : ι → ℂ := fun i => if hi : w i = a then f ⟨i, hi⟩ else 0
    have hg : b.equivFun.symm g ∈ H.eigenspace (a : ℂ) := by
      apply Module.End.mem_eigenspace_iff.mpr
      apply b.equivFun.injective
      funext i
      rw [hcoord, map_smul, Pi.smul_apply, smul_eq_mul,
        LinearEquiv.apply_symm_apply]
      by_cases hi : w i = a
      · rw [hi]
      · simp [g, hi]
    refine ⟨⟨b.equivFun.symm g, hg⟩, ?_⟩
    funext i
    change b.equivFun (b.equivFun.symm g) i.val = f i
    rw [LinearEquiv.apply_symm_apply]
    simp [g, i.property]
  let e := LinearEquiv.ofBijective restrict ⟨hinj, hsurj⟩
  rw [e.finrank_eq, Module.finrank_pi]

end BMSZ.Counting.DualGroup
