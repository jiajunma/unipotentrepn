import CombUnipotent.Specht.ChoiceLabel

/-! # Multiplicities in the restricted terms of Propositions 8.1 and 8.2 -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl
variable {K G V W : Type} [Fintype K] [Group G] [Finite G] {a b n : ℕ}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem reciprocal {L : Type} [Group L] [Finite L]
    (φ : G →* L) (ρ : Representation ℂ G V) (σ : Representation ℂ L W) :
    finrank ℂ (ρ.IntertwiningMap (σ.comp φ)) =
      finrank ℂ (σ.IntertwiningMap (coind φ ρ)) := by
  rw [← coind_hom,hom_symm]

theorem chosen_restricted (p : Nat.Partition n) (i : Branch)
    (φ : G →* SignedPerm (Doubled (Fin n))) (χ : G →* ℂ) :
    finrank ℂ (IntertwiningMap (chosen p i) ((ind φ (characterLine χ)).comp (even _).subtype)) =
      inducedMultiplicity φ χ (label (half _) p p) := by
  rw [reciprocal,ind_hom,mult_same_char _ _ _ _ (chosen_trace p i)]

theorem pair_restricted [Nonempty K] (p : Nat.Partition a) (q : Nat.Partition b)
    (e : Fin a ⊕ Fin b ≃ K) (d : Fin b ⊕ Fin a ≃ K) (φ : G →* SignedPerm K) (χ : G →* ℂ) :
    finrank ℂ (IntertwiningMap (evenLabel e p q) ((ind φ (characterLine χ)).comp (even _).subtype)) =
      inducedMultiplicity φ χ (label e p q) + inducedMultiplicity φ χ (label d q p) := by
  rw [hom_symm]
  change restricted (even K) φ χ (label e p q) = _
  rw [(signed_cut K).restriction,mult_same_char _ _ _ _ (switch_label e d p q)]

theorem reindexed_mult (p : Nat.Partition a) (q : Nat.Partition b)
    {L : Type} [Fintype L] (e : Fin a ⊕ Fin b ≃ K) (d : K ≃ L)
    (φ : G →* SignedPerm L) (χ : G →* ℂ) :
    inducedMultiplicity ((rename d.symm).comp φ) χ (label e p q) =
      inducedMultiplicity φ χ (label (e.trans d) p q) := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_mult,mean_mult]
  refine congrArg mean (funext fun g ↦ ?_)
  simp only [label,MonoidHom.comp_apply]
  rw [← bi_rename e d,show rename d (rename d.symm (φ g)) = φ g from rename_symm d.symm _]

namespace Source
variable (S : Source) (P Q : YoungDiagram) (i : Branch)

def diagTest :=
  if h : P.card + P.card = S.rank then
    let d := (half _).symm.trans (S.chart h)
    let φ := (rename d.symm).comp S.incl
    finrank ℂ (IntertwiningMap (chosen (part P) i)
      ((ind φ (characterLine S.χ)).comp (even _).subtype))
  else 0

theorem diag_test_eq : S.diagTest P i = S.mult P P := by
  by_cases h : P.card + P.card = S.rank
  · let d := (half _).symm.trans (S.chart h)
    rw [diagTest,dite_eq_left h]
    exact (chosen_restricted _ i _ _).trans
      ((reindexed_mult _ _ (half _) d S.incl S.χ).trans
        (S.mult_eq _ _ _ _ _ (part_eq _) (part_eq _)).symm)
  · rw [diagTest,dite_eq_right h,mult_zero _ _ _ h]

def pairTest :=
  if h : P.card + Q.card = S.rank then
    finrank ℂ (IntertwiningMap (evenLabel (S.chart h) (part P) (part Q))
      ((ind S.incl (characterLine S.χ)).comp (even _).subtype))
  else 0

theorem pair_test_eq (h : P ≠ Q) :
    S.pairTest P Q = S.mult P Q + S.mult Q P := by
  by_cases hr : P.card + Q.card = S.rank
  · have : Nonempty S.K := Fintype.card_pos_iff.mp (by
      change 0 < S.rank
      rw [← hr]
      by_contra! hn
      obtain ⟨p,rfl⟩ := Pieri.partition_of_card (by omega : P.card = 0)
      obtain ⟨q,rfl⟩ := Pieri.partition_of_card (by omega : Q.card = 0)
      exact h (congrArg partitionDiagram (Subsingleton.elim p q)))
    let e := S.chart hr
    let d := (sumComm _ _).trans e
    rw [pairTest,dite_eq_left hr,
      mult_eq S P Q e (part P) (part Q) (part_eq P) (part_eq Q),
      mult_eq S Q P d (part Q) (part P) (part_eq Q) (part_eq P)]
    exact pair_restricted _ _ e d _ _
  · rw [pairTest,dite_eq_right hr,mult_zero _ _ _ hr,mult_zero S Q P (by omega),add_zero]

def evenTest := if P = Q then S.diagTest P i else S.pairTest P Q

theorem even_test_eq : S.evenTest P Q i =
    S.mult P Q + if P = Q then 0 else S.mult Q P := by
  by_cases h : P = Q
  · subst Q
    simp [evenTest,diag_test_eq]
  · rw [evenTest,ite_eq_right h,ite_eq_right h,pair_test_eq _ _ _ h]

end Source

end BMSZ.Counting.Wreath
