import CombUnipotent.Specht.FrameTrace

/-! # The paired subgroup test for every ordered bipartition -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl

variable {I J K V : Type} [Fintype I] [Fintype J] [Fintype K] [AddCommGroup V] [Module ℂ V]

theorem transversal_weight (m : Doubled I → Bool)
    (h : ∀ i, m (i,false) ≠ m (i,true)) : weight m = Fintype.card I := by
  refine Fintype.card_congr (Equiv.ofBijective (fun x : {x // m x} ↦ x.val.1) ⟨?_,?_⟩)
  · rintro ⟨⟨i,b⟩,hb⟩ ⟨⟨j,c⟩,hc⟩ (rfl : i = j)
    cases b <;> cases c
    · rfl
    · exact False.elim (h i (hb.trans hc.symm))
    · exact False.elim (h i (hc.trans hb.symm))
    · rfl
  · intro i
    by_cases hi : m (i,false) = true
    · exact ⟨⟨(i,false),hi⟩,rfl⟩
    · exact ⟨⟨(i,true),by have := h i; grind⟩,rfl⟩

theorem same_phase [DecidableEq I] (m : Doubled I → Bool) (i : I)
    (h : m (i,false) = m (i,true)) : phase m (negatePair i) = 1 := by
  rw [phase,Fintype.prod_prod_type,prod_eq_single i]
  · cases hi : m (i,true) <;> simp [negatePair,h,hi]
  · intro j _ hj
    simp [negatePair,hj]
  · simp

theorem eta_unbalanced [FiniteDimensional ℂ V]
    (e : J ⊕ K ≃ Doubled I) (ρ : Representation ℂ (Perm J × Perm K) V)
    (hne : Fintype.card K ≠ Fintype.card I) :
    inducedMultiplicity (H I).subtype eta (bi e ρ) = 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_mult,Nat.cast_zero]
  simp only [bi_character,sum_mul,mean_sum]
  apply sum_eq_zero
  intro m _
  obtain ⟨i,hi⟩ : ∃ i, m.val (i,false) = m.val (i,true) := by
    by_contra! hh
    exact hne (m.prop.symm.trans (transversal_weight m.val hh))
  let y : H I := ⟨negatePair i,negate_mem i⟩
  have hy : eta y = -1 := eta_negate i
  have he : eta y⁻¹ = -1 := by
    have hh := map_mul eta y y⁻¹
    rw [mul_inv_cancel,map_one,hy,neg_one_mul] at hh
    exact neg_eq_iff_eq_neg.mp hh.symm
  refine kill e ρ _ m (fun x ↦ eta x⁻¹) y rfl ?_
  intro x
  change phase m.val (negatePair i) * eta (x*y)⁻¹ = _
  rw [same_phase _ _ hi,mul_inv_rev,map_mul,he,one_mul,neg_one_mul]

variable {a b n : ℕ}

theorem eta_all (e : Fin a ⊕ Fin b ≃ Doubled (Fin n))
    (p : Nat.Partition a) (q : Nat.Partition b) :
    inducedMultiplicity (H (Fin n)).subtype eta (label e p q) =
      if partitionDiagram p = partitionDiagram q then 1 else 0 := by
  have h := Fintype.card_congr (e.trans (half _).symm)
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  by_cases hb : b = n
  · subst b
    have ha : a = n := by omega
    subst a
    simp only [eta_balanced,partitionDiagram_injective.eq_iff]
  · have hn : partitionDiagram p ≠ partitionDiagram q := by
      intro he
      have hh : a = b := by rw [← partitionDiagram_card p,he,partitionDiagram_card q]
      omega
    rw [ite_eq_right hn]
    exact eta_unbalanced e (pairYoung p q) (by simpa using hb)

end BMSZ.Counting.Wreath
