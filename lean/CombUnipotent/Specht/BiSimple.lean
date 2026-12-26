import CombUnipotent.Specht.BiPair
import Mathlib.RepresentationTheory.Maschke

/-! # Irreducibility of the ordered bipartition representations -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm OAI.Saxl
variable {I J K G : Type} [Fintype I] [Fintype J] [Fintype K] [Group G]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
/-- Apply Maschke to a submodule of the given concrete representation.
If the endomorphism ring has dimension one, a nonzero projection spans it. -/
theorem simple_of_end [Finite G] (ρ : Representation ℂ G V)
    (h : finrank ℂ (ρ.IntertwiningMap ρ) = 1) : ρ.IsIrreducible := by
  rw [irreducible_iff_isSimpleModule_asModule]
  let A := MonoidAlgebra ℂ G
  have hn : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  rw [(IntertwiningMap.equivAlgEnd ρ).toLinearEquiv.finrank_eq] at h
  have hs : Nontrivial ρ.asModule := by
    by_contra! hh
    have : Subsingleton (Module.End A ρ.asModule) := ⟨fun f g ↦
      LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact zero_ne_one ((finrank_zero_of_subsingleton (R := ℂ)
      (M := Module.End A ρ.asModule)).symm.trans h)
  suffices IsSimpleOrder (Submodule A ρ.asModule) by exact ⟨⟩
  constructor
  intro U
  by_cases hu : U = ⊥
  · exact Or.inl hu
  right
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨p,hp⟩ := MonoidAlgebra.exists_leftInverse_of_injective U.subtype U.ker_subtype
  let E : Module.End A ρ.asModule := U.subtype ∘ₗ p
  have he : E ≠ 0 := by
    intro hzero
    have eq : E x = x := congrArg Subtype.val (LinearMap.congr_fun hp ⟨x,hx⟩)
    exact hx0 (eq.symm.trans (LinearMap.congr_fun hzero x))
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' E he).mp h 1
  refine top_unique (fun v _ ↦ ?_)
  have eq : c • E v = v := LinearMap.congr_fun hc v
  rw [← eq]
  exact U.smul_of_tower_mem c (p v).property

theorem bi_simple (e : I ⊕ J ≃ K) (ρ : Representation ℂ (Perm I) V)
    (σ : Representation ℂ (Perm J) W) [ρ.IsIrreducible] [σ.IsIrreducible] :
    (bi e (outer ρ σ)).IsIrreducible := by
  apply simple_of_end
  rw [bi_outer,IsIrreducible.finrank_intertwiningMap_self,
    IsIrreducible.finrank_intertwiningMap_self,mul_one]

variable {a b : ℕ}

abbrev young (p : Nat.Partition a) := spechtRep (partitionTableau p)

theorem young_hom (p q : Nat.Partition a) :
    finrank ℂ ((young p).IntertwiningMap (young q)) = if p = q then 1 else 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [hom_symm,mean_hom,mean_eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact spechtCharacter_orthonormal p q

theorem young_pair (e : Fin a ⊕ Fin b ≃ K) (p p' : Nat.Partition a)
    (q q' : Nat.Partition b) :
    finrank ℂ ((bi e (outer (young p) (young q))).IntertwiningMap
      (bi e (outer (young p') (young q')))) =
      if p = p' ∧ q = q' then 1 else 0 := by
  rw [bi_outer,young_hom,young_hom]
  split_ifs <;> simp_all

abbrev biGroup (e : I ⊕ J ≃ K) (ρ : Representation ℂ (Perm I × Perm J) V) :
    AddCommGroup (coindV (block e) (promote ρ)) := inferInstance

theorem young_simple (e : Fin a ⊕ Fin b ≃ K) (p : Nat.Partition a) (q : Nat.Partition b) :
    @Representation.IsIrreducible (SignedPerm K) ℂ _ _ _
      (biGroup e (outer (young p) (young q))) _ (bi e (outer (young p) (young q))) := by
  let := specht_irreducible (partitionTableau p)
  let := specht_irreducible (partitionTableau q)
  exact bi_simple e (young p) (young q)

end BMSZ.Counting.Wreath
