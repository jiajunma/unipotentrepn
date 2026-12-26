import CombUnipotent.Specht.EtaConstituents

/-! # Formula (8.16) against every simple module of the even signed group -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl
variable {n : ℕ} (cartan : Bool) {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (σ : Representation ℂ (even (Doubled (Fin n))) V)

theorem split_hom (e : Fin n ⊕ Fin n ≃ Doubled (Fin n)) (p : Nat.Partition n) :
    finrank ℂ (σ.IntertwiningMap (evenLabel e p p)) =
      finrank ℂ (σ.IntertwiningMap (selected cartan p)) +
      finrank ℂ (σ.IntertwiningMap (other cartan p)) :=
  hom_char_sum _ _ _ _ (oriented_split e p cartan)

theorem selected_pair (p q : Nat.Partition n) :
    finrank ℂ ((selected cartan p).IntertwiningMap (selected cartan q)) =
      if p = q then 1 else 0 := by
  have := selected_simple cartan p
  by_cases h : p = q
  · subst q
    rw [IsIrreducible.finrank_intertwiningMap_self,ite_eq_left rfl]
  have : Nonempty (Fin n) := by
    cases isEmpty_or_nonempty (Fin n) with
    | inr hn => exact hn
    | inl hn =>
      have hn : n = 0 := by simpa only [Fintype.card_fin] using (Fintype.card_eq_zero (α := Fin n))
      subst n
      exact False.elim (h (Subsingleton.elim _ _))
  have hz :
      finrank ℂ ((evenLabel (half _) p p).IntertwiningMap (evenLabel (half _) q q)) = 0 := by
    rw [even_pair]
    simp [partitionDiagram_injective.eq_iff,h]
  rw [hom_symm,split_hom cartan,hom_symm _ (selected cartan p),split_hom cartan] at hz
  rw [ite_eq_right h]
  omega

theorem selected_sound (p : Nat.Partition n) (he : Nonempty (σ.Equiv (selected cartan p))) :
    inducedMultiplicity (embeddingH (Fin n) cartan) eta σ = 1 :=
  (mult_same_char _ _ _ _ (char_iso he.some)).trans (selected_eta cartan p).1

variable [σ.IsIrreducible]

theorem selected_complete (h : 0 < inducedMultiplicity (embeddingH (Fin n) cartan) eta σ) :
    ∃ p : Nat.Partition n, Nonempty (σ.Equiv (selected cartan p)) := by
  obtain ⟨a,b,e,p,q,hf⟩ := even_cover σ
  by_cases hp : partitionDiagram p = partitionDiagram q
  · have hb : a = b := by rw [← partitionDiagram_card p,hp,partitionDiagram_card q]
    subst b
    have he : p = q := partitionDiagram_injective hp
    subst q
    have ha := Fintype.card_congr (e.trans (half _).symm)
    simp only [Fintype.card_sum,Fintype.card_fin] at ha
    have he : a = n := by omega
    subst a
    rw [split_hom cartan] at hf
    rcases Nat.add_pos_iff_pos_or_pos.mp hf with hf|hf
    · exact ⟨p,equiv_of_pair _ _ inferInstance (selected_simple cartan p) hf⟩
    cases isEmpty_or_nonempty (Fin n) with
    | inl h0 => rw [other_absent] at hf; exact False.elim (lt_irrefl _ hf)
    | inr hn =>
      obtain ⟨f⟩ := equiv_of_pair _ _ inferInstance (selected_simple_pos cartan p).2 hf
      rw [mult_same_char _ _ _ _ (char_iso f),(selected_eta cartan p).2] at h
      exact False.elim (lt_irrefl _ h)
  · have : Nonempty (Doubled (Fin n)) := by
      cases isEmpty_or_nonempty (Doubled (Fin n)) with
      | inr hn => exact hn
      | inl hn =>
        have hk := Fintype.card_congr e
        simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_eq_zero] at hk
        have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst a b
        exact False.elim (hp (congrArg partitionDiagram (Subsingleton.elim p q)))
    obtain ⟨f⟩ := equiv_of_pair _ _ inferInstance (even_simple e p q hp) hf
    rw [mult_same_char _ _ _ _ (char_iso f),even_eta,ite_eq_right hp] at h
    exact False.elim (lt_irrefl _ h)

/-- Equality of multiplicities for the second line of (8.16), including t = 0. -/
theorem eta_even_sum :
    inducedMultiplicity (embeddingH (Fin n) cartan) eta σ =
      ∑ p : Nat.Partition n, finrank ℂ ((selected cartan p).IntertwiningMap σ) := by
  by_cases h : 0 < inducedMultiplicity (embeddingH (Fin n) cartan) eta σ
  · obtain ⟨q,⟨f⟩⟩ := selected_complete cartan σ h
    rw [selected_sound cartan σ q ⟨f⟩]
    simp_rw [hom_same_char _ _ _ (char_iso f),selected_pair]
    rw [sum_ite_eq',ite_eq_left (mem_univ _)]
  · rw [Nat.eq_zero_of_not_pos h]
    symm
    refine sum_eq_zero fun p _ ↦ Nat.eq_zero_of_not_pos (fun hp ↦ h ?_)
    rw [hom_symm] at hp
    rw [selected_sound cartan σ p (equiv_of_pair _ _ inferInstance (selected_simple cartan p) hp)]
    exact zero_lt_one

end BMSZ.Counting.Wreath
