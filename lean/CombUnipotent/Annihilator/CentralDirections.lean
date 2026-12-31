import CombUnipotent.Annihilator.CartanPolynomial

/-! # Weyl fixed directions need no lattice density hypothesis -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots.Lattice
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} (Q : R.Lattice)

/-- Reflections act by the identity modulo the complex span of the lattice. -/
theorem difference (w : R.weyl) (ν : B.Weight) :
    ν - w.val ν ∈ Submodule.span ℂ (Q.Q : Set B.Weight) := by
  let U := Submodule.span ℂ (Q.Q : Set B.Weight)
  suffices ∀ x : B.Weight, x - w.val x ∈ U from this ν
  refine Subgroup.closure_induction (motive := fun u _ ↦ ∀ x : B.Weight, x - u x ∈ U)
    ?_ ?_ ?_ ?_ w.prop
  · rintro _ ⟨α,rfl⟩ x
    rw [R.reflect_apply,sub_sub_cancel]
    exact U.smul_mem _ (Submodule.subset_span (Q.roots (AddSubgroup.subset_closure α.prop)))
  · intro x
    exact (sub_self x).symm ▸ U.zero_mem
  · intro u v _ _ hu hv x
    exact (sub_add_sub_cancel x (v x) (u (v x))) ▸ U.add_mem (hv x) (hu (v x))
  intro u _ hu x
  have h := U.neg_mem (hu (u.symm x))
  rwa [LinearEquiv.apply_symm_apply,neg_sub] at h

theorem split_weight (hg : RootGeometry R) (ν : B.Weight) :
    ∃ β ∈ Submodule.span ℂ (Q.Q : Set B.Weight), ∃ δ : B.Weight,
      (∀ w : R.weyl, w.val δ = δ) ∧ ν = β + δ := by
  have := hg.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  let n : ℂ := Fintype.card R.weyl
  have hn : n ≠ 0 := by unfold n; exact_mod_cast Fintype.card_ne_zero
  let δ := n⁻¹ • ∑ w : R.weyl, w.val ν
  refine ⟨ν-δ,?_,δ,?_,(sub_add_cancel _ _).symm⟩
  · have e : ν-δ = n⁻¹ • ∑ w : R.weyl, (ν - w.val ν) := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,smul_sub,
        ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦ Q.difference _ ν)
  intro w
  dsimp only [δ]
  rw [map_smul,map_sum]
  exact congrArg (n⁻¹ • ·) (Fintype.sum_equiv (Equiv.mulLeft w) _ _ (fun _ ↦ rfl))

end BMSZ.Counting.Continuation.AV.Flag.Roots.Lattice
