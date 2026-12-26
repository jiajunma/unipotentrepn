import CombUnipotent.Specht.RenameLabel

/-! # Every simple subgroup representation occurs below a signed label -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm
variable {G V U W X : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

theorem hom_char_sum (ρ : Representation ℂ G V) (σ : Representation ℂ G U)
    (τ : Representation ℂ G W) (π : Representation ℂ G X)
    (hs : ∀ g, σ.character g = τ.character g + π.character g) :
    finrank ℂ (ρ.IntertwiningMap σ) =
    finrank ℂ (ρ.IntertwiningMap τ) + finrank ℂ (ρ.IntertwiningMap π) := by
  let := Fintype.ofFinite G
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add,mean_hom,mean_hom,mean_hom]
  simp only [mean_eq,hs,add_mul,sum_add_distrib,mul_add]

variable {n : ℕ} (φ : G →* SignedPerm (Fin n)) (ρ : Representation ℂ G V)

theorem subgroup_dimension (hi : Function.Injective φ) :
    (∑ k : Index n, (model k).character 1 *
      finrank ℂ (ρ.IntertwiningMap ((model k).comp φ))) =
      (Nat.card G : ℂ)⁻¹ * (Nat.card (SignedPerm (Fin n)) * ρ.character 1) := by
  let := Fintype.ofFinite G
  have hx k g : character ((model k).comp φ) g = (model k).character (φ g) := rfl
  have he (g) : φ g = 1 ↔ g = 1 := (map_eq_one_iff φ hi)
  simp only [mean_hom,hx,← mean_mul,← mean_sum,← mul_assoc,← sum_mul,regular_model,
    ite_mul,zero_mul,he]
  rw [mean_eq,sum_ite_eq',ite_eq_left (mem_univ _),inv_one,mul_assoc]

theorem signed_cover [ρ.IsIrreducible] (hi : Function.Injective φ) :
    ∃ k : Index n, 0 < finrank ℂ (ρ.IntertwiningMap ((model k).comp φ)) := by
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hv : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  by_contra! hn
  have hd := subgroup_dimension φ ρ hi
  simp only [fun k ↦ Nat.eq_zero_of_le_zero (hn k),Nat.cast_zero,mul_zero,sum_const_zero,
    char_one] at hd
  exact (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := SignedPerm (Fin n))).ne') (Nat.cast_ne_zero.mpr
      (finrank_pos (R := ℂ) (M := V)).ne'))) hd.symm

variable {K : Type} [Fintype K]

theorem even_cover (σ : Representation ℂ (even K) V) [σ.IsIrreducible] :
    ∃ (a b : ℕ) (e : Fin a ⊕ Fin b ≃ K) (p : Nat.Partition a) (q : Nat.Partition b),
      0 < finrank ℂ (σ.IntertwiningMap (evenLabel e p q)) := by
  let d := Fintype.equivFin K
  let ψ := (rename d).comp (even K).subtype
  have hi : Function.Injective ψ := (signedCongr d).injective.comp Subtype.val_injective
  obtain ⟨⟨r,p,q⟩,h⟩ := signed_cover ψ σ hi
  refine ⟨_,_,(cuts r).trans d.symm,p,q,?_⟩
  have hh : (evenLabel ((cuts r).trans d.symm) p q).character =
      character ((model ⟨r,p,q⟩).comp ψ) := by
    funext g
    exact (congrArg (bi ((cuts r).trans d.symm) (pairYoung p q)).character
      (rename_symm d g.val).symm).trans (bi_rename (cuts r) d.symm _ _)
  rw [hom_same_char _ _ _ hh]
  exact h

end BMSZ.Counting.Wreath
