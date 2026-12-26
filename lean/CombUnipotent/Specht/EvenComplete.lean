import CombUnipotent.Specht.SignedCover
import CombUnipotent.Specht.BranchSplit

/-! # Exhaustion of the even Weyl group by unordered pairs and the two diagonal branches -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl
variable {K V : Type} [Fintype K] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (σ : Representation ℂ (even K) V) [σ.IsIrreducible]

theorem zero_complete [IsEmpty K] {a b : ℕ} (e : Fin a ⊕ Fin b ≃ K)
    (p : Nat.Partition a) (q : Nat.Partition b) :
    Nonempty (σ.Equiv (evenLabel e p q)) := by
  have hi := simple_of_end _ (empty_pair e p q)
  obtain ⟨r,s,d,t,u,hd⟩ := even_cover σ
  have hc := Fintype.card_congr (e.trans d.symm)
  have hk := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_eq_zero] at hc hk
  have ha : a = r := by omega
  have hb : b = s := by omega
  subst r s
  have hz : a = 0 := by omega
  have hz' : b = 0 := by omega
  subst a b
  have ht : t = p := Subsingleton.elim _ _
  have hu : u = q := Subsingleton.elim _ _
  subst t u
  apply equiv_of_pair σ _ inferInstance hi
  have he : (evenLabel d p q).character = (evenLabel e p q).character := by
    funext g
    exact congrFun (change_character d e (pairYoung p q)) g.val
  rwa [hom_same_char σ _ _ he] at hd

variable [Nonempty K]

theorem diagonal_cover {n : ℕ} (e : Fin n ⊕ Fin n ≃ K) (p : Nat.Partition n)
    (d : K ≃ Doubled (Fin n))
    (h : 0 < finrank ℂ (σ.IntertwiningMap (evenLabel e p p))) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ Nonempty (σ.Equiv (branch (youngMetric p) d a)) := by
  have : Nonempty (Fin n) := ⟨(d (Classical.arbitrary K)).1⟩
  let := specht_irreducible (partitionTableau p)
  rw [hom_char_sum _ _ _ _ (branch_split e p d)] at h
  rcases Nat.add_pos_iff_pos_or_pos.mp h with hp|hp
  · exact ⟨1,Or.inl rfl,equiv_of_pair _ _ inferInstance
      (branch_simple _ _ _ (Or.inl rfl)) hp⟩
  · exact ⟨-1,Or.inr rfl,equiv_of_pair _ _ inferInstance
      (branch_simple _ _ _ (Or.inr rfl)) hp⟩

theorem even_complete :
    (∃ (a b : ℕ) (e : Fin a ⊕ Fin b ≃ K) (p : Nat.Partition a) (q : Nat.Partition b),
      partitionDiagram p ≠ partitionDiagram q ∧ Nonempty (σ.Equiv (evenLabel e p q))) ∨
    (∃ (n : ℕ) (d : K ≃ Doubled (Fin n)) (p : Nat.Partition n) (a : ℂ),
      (a = 1 ∨ a = -1) ∧ Nonempty (σ.Equiv (branch (youngMetric p) d a))) := by
  obtain ⟨a,b,e,p,q,he⟩ := even_cover σ
  by_cases h : partitionDiagram p = partitionDiagram q
  · right
    have hb : a = b := by rw [← partitionDiagram_card p,h,partitionDiagram_card q]
    subst b
    have hu : p = q := partitionDiagram_injective h
    subst q
    exact ⟨a,e.symm.trans (half _),p,diagonal_cover σ e p _ he⟩
  · exact Or.inl ⟨a,b,e,p,q,h,equiv_of_pair _ _ inferInstance (even_simple e p q h) he⟩

end BMSZ.Counting.Wreath
