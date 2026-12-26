import CombUnipotent.Specht.TwistBlocks

/-! # The two Kronecker terms for the even signed group -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm OAI.Saxl

theorem hom_same_char {G V W U : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (τ : Representation ℂ G U)
    (he : σ.character = τ.character) :
    finrank ℂ (ρ.IntertwiningMap σ) = finrank ℂ (ρ.IntertwiningMap τ) := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_hom,mean_hom,he]

variable {K : Type} [Fintype K] {a b c l : ℕ}
  (e : Fin a ⊕ Fin b ≃ K) (d : Fin c ⊕ Fin l ≃ K)
  (p : Nat.Partition a) (q : Nat.Partition b) (t : Nat.Partition c) (u : Nat.Partition l)

theorem label_pair :
    finrank ℂ ((label e p q).IntertwiningMap (label d t u)) =
    if partitionDiagram p = partitionDiagram t ∧ partitionDiagram q = partitionDiagram u
    then 1 else 0 := by
  by_cases h : b = l
  · subst l
    have hc := Fintype.card_congr (e.trans d.symm)
    simp at hc
    subst c
    rw [hom_same_char _ _ _ (change_character d e (pairYoung t u))]
    simp only [partitionDiagram_injective.eq_iff]
    exact young_pair e p t q u
  · have hn : partitionDiagram q ≠ partitionDiagram u := fun he ↦ h (by
      rw [← partitionDiagram_card q,he,partitionDiagram_card u])
    rw [ite_eq_right (fun he ↦ hn he.2)]
    exact different_weight e d (pairYoung p q) (pairYoung t u) (by simpa using h)

abbrev evenLabel : Representation ℂ (even K) (coindV (block e) (promote (pairYoung p q))) :=
  (label e p q).comp (even K).subtype

theorem even_empty [IsEmpty K] : even K = ⊤ := by
  apply top_unique
  intro g _
  rw [mem_even,parity_apply]
  simp

theorem empty_pair [IsEmpty K] :
    finrank ℂ ((evenLabel e p q).IntertwiningMap (evenLabel e p q)) = 1 := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_hom]
  have he := congrArg (Nat.cast (R := ℂ)) (label_pair e e p q p q)
  simp only [and_self,ite_true,mean_hom] at he
  rw [← he]
  exact mean_equiv (MulEquiv.subgroupCongr (even_empty (K := K)) |>.trans
    Subgroup.topEquiv).toEquiv (fun _ ↦ rfl)

variable [Nonempty K]

theorem even_pair :
    finrank ℂ ((evenLabel e p q).IntertwiningMap (evenLabel d t u)) =
    (if partitionDiagram p = partitionDiagram t ∧ partitionDiagram q = partitionDiagram u
      then 1 else 0) +
    (if partitionDiagram p = partitionDiagram u ∧ partitionDiagram q = partitionDiagram t
      then 1 else 0) := by
  rw [evenLabel,evenLabel,(signed_cut K).hom,
    hom_same_char _ _ _ (switch_label d ((sumComm _ _).trans d) t u),label_pair,label_pair]

theorem even_simple (hne : partitionDiagram p ≠ partitionDiagram q) :
    (evenLabel e p q).IsIrreducible := by
  apply simple_of_end
  rw [even_pair]
  simp [hne]

theorem even_diagonal (f : Fin a ⊕ Fin a ≃ K) :
    finrank ℂ ((evenLabel f p p).IntertwiningMap (evenLabel f p p)) = 2 := by
  rw [even_pair]
  simp

theorem equiv_of_pair {G V W : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    (hd : 0 < finrank ℂ (ρ.IntertwiningMap σ)) : Nonempty (ρ.Equiv σ) := by
  have := finrank_pos_iff.mp hd
  obtain ⟨F,hF⟩ := exists_ne (0 : ρ.IntertwiningMap σ)
  exact ⟨F.ofBijective ((IsIrreducible.bijective_or_eq_zero F).resolve_right hF)⟩

theorem even_swap (f : Fin b ⊕ Fin a ≃ K)
    (hne : partitionDiagram p ≠ partitionDiagram q) :
    Nonempty ((evenLabel e p q).Equiv (evenLabel f q p)) := by
  apply equiv_of_pair _ _ (even_simple e p q hne) (even_simple f q p hne.symm)
  rw [even_pair]
  simp [hne]

end BMSZ.Counting.Wreath
