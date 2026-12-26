import CombUnipotent.CountingProof.WeylSplit

/-! # Irreducibility of the two type D summands, including rank two -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Perm I) V}
open LinearMap Representation

namespace Metric
variable [FiniteDimensional ℂ V] (M : Metric ρ)
  {a : ℂ} {F : model ρ ρ}
variable [Fintype I] {U : Submodule ℂ (model ρ ρ)}
  {g : SignedPerm (Doubled I)}

theorem parity_inv (g : SignedPerm (Doubled I)) : parity g⁻¹ = parity g := by
  have h := map_mul parity g⁻¹ g
  rw [inv_mul_cancel,map_one] at h
  exact (mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (parity_sq g)))
    (h.symm.trans (parity_sq g).symm)

omit [FiniteDimensional ℂ V] in
/-- A space invariant under W′ together with its odd translate
generates a W-invariant subspace. -/
theorem sum_stable (hg : parity g = -1)
    (hu : ∀ k ∈ even (Doubled I), ∀ F ∈ U, action ρ ρ k F ∈ U) :
    ∀ k, ∀ F ∈ U ⊔ U.map (action ρ ρ g), action ρ ρ k F ∈ U ⊔ U.map (action ρ ρ g) := by
  have hh (k) (F) (hf : F ∈ U) : action ρ ρ k F ∈ U ⊔ U.map (action ρ ρ g) := by
    rcases mul_self_eq_one_iff.mp (parity_sq k) with h|h
    · exact Submodule.mem_sup_left (hu k (mem_even.mpr h) _ hf)
    have he : g⁻¹*k ∈ even (Doubled I) := by
      rw [mem_even,map_mul,parity_inv,hg,h]; simp
    refine Submodule.mem_sup_right ⟨_,hu _ he F hf,?_⟩
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left]
  intro k F hf
  obtain ⟨D,hd,_,⟨E,he,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add,← mul_apply_eq_comp,← map_mul]
  exact Submodule.add_mem _ (hh _ _ hd) (hh _ _ he)

theorem part_simple [ρ.IsIrreducible] (hg : parity g = -1) (ha : a ≠ 0)
    (he : U ≤ M.part a) (hne : U ≠ ⊥)
    (hu : ∀ k ∈ even (Doubled I), ∀ F ∈ U, action ρ ρ k F ∈ U) : U = M.part a := by
  have ht := whole (sum_stable hg hu)
    (show U ⊔ U.map (action ρ ρ g) ≠ ⊥ from
      fun h ↦ hne (eq_bot_iff.mpr (le_sup_left.trans h.le)))
  refine le_antisymm he fun D hd ↦ ?_
  obtain ⟨X,hx,_,⟨Y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp
    (show D ∈ U ⊔ U.map (action ρ ρ g) by rw [ht]; trivial)
  have hq := (M.part a).sub_mem hd (he hx)
  rw [add_sub_cancel_left] at hq
  rw [M.part_neg ha hq (M.part_odd (he hy) hg),add_zero]
  exact hx

theorem irreducible [ρ.IsIrreducible] (hg : parity g = -1) (ha : a ≠ 0)
    (hn : ∃ F ∈ M.part a, F ≠ 0) :
    IsSimpleOrder (Subrepresentation (M.restricted a).toRepresentation) := by
  let R := M.restricted a
  obtain ⟨F,hf,hne⟩ := hn
  have ht : Nontrivial (Subrepresentation R.toRepresentation) := by
    refine ⟨⊥,⊤,fun he ↦ hne ?_⟩
    have h : (⟨F,hf⟩ : R.toSubmodule) ∈ (⊥ : Subrepresentation R.toRepresentation) := by
      rw [he]; trivial
    exact congrArg Subtype.val (show (⟨F,hf⟩ : R.toSubmodule) = 0 from h)
  constructor
  intro S
  let U := S.toSubmodule.map R.toSubmodule.subtype
  have hu (k) (hk : k ∈ even (Doubled I)) : ∀ X ∈ U, action ρ ρ k X ∈ U := by
    rintro _ ⟨X,hX,rfl⟩
    exact ⟨_,S.apply_mem_toSubmodule ⟨k,hk⟩ hX,rfl⟩
  by_cases hb : U = ⊥
  · left
    apply Subrepresentation.ext
    apply eq_bot_iff.mpr
    intro X hX
    have hh : X.val ∈ U := ⟨X,hX,rfl⟩
    rw [hb] at hh
    exact (show X = 0 from Subtype.ext hh)
  right
  have he : U = M.part a := M.part_simple hg ha (Submodule.map_subtype_le _ _) hb hu
  apply Subrepresentation.ext
  apply eq_top_iff.mpr
  intro X _
  have hx : X.val ∈ U := he.symm ▸ X.prop
  obtain ⟨Y,hY,hxy⟩ := hx
  exact (show Y = X from Subtype.ext hxy) ▸ hY

theorem irreducible_pair [ρ.IsIrreducible] [Nonempty I] :
    IsSimpleOrder (Subrepresentation (M.restricted 1).toRepresentation) ∧
    IsSimpleOrder (Subrepresentation (M.restricted (-1)).toRepresentation) := by
  obtain ⟨g,hg⟩ := odd_exists (I := I)
  exact ⟨M.irreducible hg one_ne_zero M.pos_vector,
    M.irreducible hg (neg_ne_zero.mpr one_ne_zero) M.neg_vector⟩

end Metric
end BMSZ.Counting.Paired
