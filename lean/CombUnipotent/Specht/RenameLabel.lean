import CombUnipotent.Specht.EtaAll

/-! # Reindexing the signed and even models on arbitrary finite coordinate sets -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm
variable {I J K L V U : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

theorem parity_rename (d : K ≃ L) (g : SignedPerm K) : parity (rename d g) = parity g := by
  rw [parity_apply,← Equiv.prod_comp d]
  simp only [rename_sign,parity_apply]

def evenCongr (d : K ≃ L) : even K ≃* even L where
  toFun g := ⟨rename d g.val,mem_even.mpr ((parity_rename d _).trans (mem_even.mp g.prop))⟩
  invFun g := ⟨rename d.symm g.val,mem_even.mpr
    ((parity_rename d.symm _).trans (mem_even.mp g.prop))⟩
  left_inv _ := Subtype.ext (rename_symm _ _)
  right_inv _ := Subtype.ext (rename_symm d.symm _)
  map_mul' g h := Subtype.ext (map_mul (rename d) g.val h.val)

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] in
theorem block_trans (e : I ⊕ J ≃ K) (d : K ≃ L) (x : SignedPerm I × SignedPerm J) :
    block (e.trans d) x = rename d (block e x) := by
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    obtain ⟨i|j,rfl⟩ := (e.trans d).surjective k <;>
    rw [show (e.trans d) _ = d (e _) from rfl] <;> simp [block,rename,permCongr]

theorem bi_rename (e : I ⊕ J ≃ K) (d : K ≃ L) (ρ : Representation ℂ (Perm I × Perm J) V)
    (g : SignedPerm K) :
    (bi (e.trans d) ρ).character (rename d g) = (bi e ρ).character g := by
  let := Fintype.ofFinite (SignedPerm K)
  let := Fintype.ofFinite (SignedPerm L)
  let := Fintype.ofFinite (SignedPerm I × SignedPerm J)
  rw [bi,bi,coind_char,coind_char]
  symm
  refine Fintype.sum_equiv (signedCongr d).toEquiv _ _ ?_
  intro x
  have hi : Function.Injective (rename d) := (signedCongr d).injective
  simp only [show ∀ y, (signedCongr d).toEquiv y = rename d y from fun _ ↦ rfl,
    block_trans,← map_mul,hi.eq_iff]

theorem hom_reindex {G H : Type} [Group G] [Group H] [Finite G] [Finite H] (d : G ≃* H)
    (ρ : Representation ℂ G V) (σ : Representation ℂ H U) :
    finrank ℂ (IntertwiningMap (ρ.comp d.symm.toMonoidHom) σ) =
      finrank ℂ (IntertwiningMap ρ (σ.comp d.toMonoidHom)) := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_hom,mean_hom]
  symm
  refine mean_equiv d.toEquiv (fun g ↦ ?_)
  change _ * ρ.character g⁻¹ = _ * ρ.character (d.symm (d g)⁻¹)
  rw [map_inv,d.symm_apply_apply]
  rfl

theorem simple_reindex {G H : Type} [Group G] [Group H] [Finite G] [Finite H] (d : G ≃* H)
    (ρ : Representation ℂ H V) (h : ρ.IsIrreducible) :
    IsIrreducible (ρ.comp d.toMonoidHom) := by
  apply simple_of_end
  rw [← IsIrreducible.finrank_intertwiningMap_self (ρ := ρ)]
  apply Nat.cast_injective (R := ℂ)
  rw [mean_hom,mean_hom]
  exact mean_equiv d.toEquiv fun g ↦ by
    change ρ.character (d g) * ρ.character (d g⁻¹) = _
    rw [map_inv]
    rfl

end BMSZ.Counting.Wreath
