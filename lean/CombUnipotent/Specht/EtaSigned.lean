import CombUnipotent.Specht.EtaExhaustion

/-! # Formula (8.16) against every simple module of the full signed group -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl
variable {K V : Type} [Fintype K] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem full_cover (σ : Representation ℂ (SignedPerm K) V) [σ.IsIrreducible] :
    ∃ (a b : ℕ) (e : Fin a ⊕ Fin b ≃ K) (p : Nat.Partition a) (q : Nat.Partition b),
      Nonempty (σ.Equiv (label e p q)) := by
  let d := Fintype.equivFin K
  have hi : Function.Injective (rename d) := (signedCongr d).injective
  obtain ⟨⟨r,p,q⟩,h⟩ := signed_cover _ σ hi
  refine ⟨_,_,(cuts r).trans d.symm,p,q,equiv_of_pair _ _ inferInstance (label_simple _ _ _) ?_⟩
  have hh : (label ((cuts r).trans d.symm) p q).character =
      character ((model ⟨r,p,q⟩).comp (rename d)) := by
    funext g
    exact (congrArg (bi ((cuts r).trans d.symm) (pairYoung p q)).character
      (rename_symm d g).symm).trans (bi_rename (cuts r) d.symm _ _)
  rwa [hom_same_char _ _ _ hh]

variable {n a b : ℕ}

theorem diagonal_sum (e : Fin a ⊕ Fin b ≃ Doubled (Fin n))
    (p : Nat.Partition a) (q : Nat.Partition b) :
    (∑ t : Nat.Partition n,
      finrank ℂ ((label (half _) t t).IntertwiningMap (label e p q))) =
      if partitionDiagram p = partitionDiagram q then 1 else 0 := by
  simp_rw [label_pair]
  by_cases h : partitionDiagram p = partitionDiagram q
  · have hb : a = b := by rw [← partitionDiagram_card p,h,partitionDiagram_card q]
    subst b
    have hp : p = q := partitionDiagram_injective h
    subst q
    have hc := Fintype.card_congr (e.trans (half _).symm)
    simp only [Fintype.card_sum,Fintype.card_fin] at hc
    have hn : a = n := by omega
    subst a
    simp only [and_self,partitionDiagram_injective.eq_iff,ite_true,sum_ite_eq',mem_univ]
  · rw [ite_eq_right h]
    exact sum_eq_zero (fun t _ ↦ ite_eq_right (fun he ↦ h (he.1.symm.trans he.2)))

theorem eta_signed_sum (σ : Representation ℂ (SignedPerm (Doubled (Fin n))) V)
    [σ.IsIrreducible] :
    inducedMultiplicity (H (Fin n)).subtype eta σ =
      ∑ p : Nat.Partition n, finrank ℂ ((label (half _) p p).IntertwiningMap σ) := by
  obtain ⟨a,b,e,p,q,⟨f⟩⟩ := full_cover σ
  rw [mult_same_char _ _ _ _ (char_iso f),eta_all]
  simp_rw [hom_same_char _ _ _ (char_iso f)]
  exact (diagonal_sum e p q).symm

end BMSZ.Counting.Wreath
