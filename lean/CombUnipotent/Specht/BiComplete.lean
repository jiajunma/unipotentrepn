import CombUnipotent.Specht.BiRegular

/-! # Exhaustion by signed Specht labels, including rank zero -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm OAI.Saxl
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev Index (n : ℕ) :=
  Σ r : Fin (n+1), Nat.Partition (n-r.val) × Nat.Partition r.val

def irreps (k : Index n) : FDRep ℂ (SignedPerm (Fin n)) :=
  FDRep.of (label (cuts k.1) k.2.1 k.2.2)

abbrev model (k : Index n) : Representation ℂ (SignedPerm (Fin n)) (irreps k).V := (irreps k).ρ

theorem model_simple (k : Index n) : (model k).IsIrreducible := label_simple _ _ _

theorem model_pair (k l : Index n) :
    finrank ℂ ((model k).IntertwiningMap (model l)) = if k = l then 1 else 0 := by
  obtain ⟨r,p,q⟩ := k
  obtain ⟨s,t,u⟩ := l
  by_cases h : r = s
  · subst s
    have he : (⟨r,p,q⟩ : Index n) = ⟨r,t,u⟩ ↔ p = t ∧ q = u := by simp
    simp only [he]
    exact young_pair (cuts r) p t q u
  · rw [ite_eq_right (fun he ↦ h (congrArg Sigma.fst he))]
    exact different_weight (cuts r) (cuts s) (pairYoung p q) (pairYoung t u)
      (by rw [Fintype.card_fin,Fintype.card_fin];exact fun e ↦ h (Fin.ext e))

theorem regular_model (g : SignedPerm (Fin n)) :
    (∑ k : Index n, (model k).character 1 * (model k).character g) =
      if g = 1 then (Nat.card (SignedPerm (Fin n)) : ℂ) else 0 := by
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  exact signed_regular g

theorem model_dimension (ρ : Representation ℂ (SignedPerm (Fin n)) V) :
    (∑ k : Index n, (model k).character 1 * finrank ℂ (ρ.IntertwiningMap (model k))) =
      ρ.character 1 := by
  let := Fintype.ofFinite (SignedPerm (Fin n))
  simp only [mean_hom,← mean_mul,← mean_sum,← mul_assoc,← sum_mul,regular_model,
    ite_mul,zero_mul]
  rw [mean_eq,sum_ite_eq',ite_eq_left (mem_univ _),inv_one,
    inv_mul_cancel_left₀ (complex_card_ne_zero _)]

theorem complete (ρ : Representation ℂ (SignedPerm (Fin n)) V) [ρ.IsIrreducible] :
    ∃! k : Index n, Nonempty (ρ.Equiv (model k)) := by
  let G := SignedPerm (Fin n)
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hv : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  have he : ∃ k : Index n, Nonempty (ρ.Equiv (model k)) := by
    by_contra hn
    push Not at hn
    have hz (k : Index n) : finrank ℂ (ρ.IntertwiningMap (model k)) = 0 := by
      let := model_simple k
      have : IsEmpty (ρ.Equiv (model k)) := hn k
      exact finrank_zero_of_subsingleton
    have hd := model_dimension ρ
    simp only [hz,Nat.cast_zero,mul_zero,sum_const_zero,char_one] at hd
    exact (Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := V)).ne') hd.symm
  obtain ⟨k,⟨e⟩⟩ := he
  refine ⟨k,⟨e⟩,?_⟩
  rintro l ⟨a⟩
  by_contra h
  have heq : (model l).character = (model k).character :=
    (char_iso a).symm.trans (char_iso e)
  have hi : (finrank ℂ ((model l).IntertwiningMap (model k)) : ℂ) =
      (finrank ℂ ((model k).IntertwiningMap (model k)) : ℂ) := by
    rw [mean_hom,mean_hom,heq]
  simp [model_pair,h] at hi

end BMSZ.Counting.Wreath
