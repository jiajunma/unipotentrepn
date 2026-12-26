import CombUnipotent.Specht.CoindTrace
import CombUnipotent.Specht.BlockAverage

/-! # The character of coinduction as a sum over coset representatives -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open OAI.Saxl
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  (φ : H →* G) (ρ : Representation ℂ H V)

def cosetTerm [Finite H] (g a : G) : ℂ :=
  let := Fintype.ofFinite H
  ∑ k, if a * φ k = g * a then ρ.character k else 0

theorem term_sum [Fintype H] (g a : G) :
    cosetTerm φ ρ g a = ∑ k, if a * φ k = g * a then ρ.character k else 0 := by
  unfold cosetTerm
  rw [Subsingleton.elim (Fintype.ofFinite H) (inferInstance : Fintype H)]

theorem coset_change [Finite H] (g a : G) (y : H) :
    cosetTerm φ ρ g (a * φ y) = cosetTerm φ ρ g a := by
  let := Fintype.ofFinite H
  rw [term_sum,term_sum]
  refine Fintype.sum_equiv (MulAut.conj y).toEquiv _ _ ?_
  intro k
  change _ = if a * φ (y*k*y⁻¹) = g*a then ρ.character (y*k*y⁻¹) else 0
  rw [char_conj,map_mul,map_mul,map_inv,← mul_assoc,← mul_assoc,mul_inv_eq_iff_eq_mul,
    ← mul_assoc]

theorem term_zero [Finite H] (g a : G) (hz : ∀ h, a * φ h ≠ g*a) :
    cosetTerm φ ρ g a = 0 := by
  let := Fintype.ofFinite H
  rw [term_sum]
  simp [hz]

theorem term_eval [Finite H] (hi : Function.Injective φ) (g a : G) (h : H)
    (he : a * φ h = g*a) : cosetTerm φ ρ g a = ρ.character h := by
  let := Fintype.ofFinite H
  rw [term_sum,← he]
  simp only [mul_right_inj,hi.eq_iff,sum_ite_eq',mem_univ,ite_true]

theorem character_cosets [Finite H] [Finite G] [FiniteDimensional ℂ V]
    {X : Type} [Fintype X] (a : X → G) (e : X × H ≃ G) (he : ∀ x h, e (x,h) = a x * φ h)
    (g : G) :
    (coind φ ρ).character g = ∑ x, cosetTerm φ ρ g (a x) := by
  let := Fintype.ofFinite H
  let := Fintype.ofFinite G
  rw [coind_char,← Equiv.sum_comp (e.trans (Equiv.inv G)),Fintype.sum_prod_type]
  refine sum_congr rfl (fun x _ ↦ ?_)
  have aux (b : G) :
      mean (fun h ↦ if φ h * b⁻¹ = b⁻¹ * g then ρ.character h else 0) =
        (Nat.card H : ℂ)⁻¹ * cosetTerm φ ρ g b := by
    rw [mean_eq,term_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [mul_inv_eq_iff_eq_mul,mul_assoc,eq_inv_mul_iff_mul_eq]
  simp only [Equiv.trans_apply,Equiv.inv_apply,he,aux,coset_change,sum_const,card_univ,
    nsmul_eq_mul,← Nat.card_eq_fintype_card]
  exact mul_inv_cancel_left₀ (complex_card_ne_zero _) _

theorem hom_symm [Finite G] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (A : Representation ℂ G V) (B : Representation ℂ G W) :
    finrank ℂ (A.IntertwiningMap B) = finrank ℂ (B.IntertwiningMap A) := by
  let := Fintype.ofFinite G
  apply Nat.cast_injective (R := ℂ)
  rw [hom_avg,hom_avg,average,average]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  simp [mul_comm]

theorem ind_coind [Finite G] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Finite H] (B : Representation ℂ G W) :
    finrank ℂ ((ind φ ρ).IntertwiningMap B) =
    finrank ℂ ((coind φ ρ).IntertwiningMap B) := by
  rw [hom_symm (coind φ ρ)]
  refine (Rep.homLinearEquiv (Rep.ind φ (Rep.of ρ)) (Rep.of B)).finrank_eq.symm.trans ?_
  refine (Rep.indResHomEquiv.{0} φ _ _).finrank_eq.trans ?_
  refine (Rep.homLinearEquiv _ _).finrank_eq.trans ?_
  refine (hom_symm ρ (B.comp φ)).trans ?_
  refine (Rep.homLinearEquiv (Rep.res φ (Rep.of B)) (Rep.of ρ)).finrank_eq.symm.trans ?_
  refine (Rep.resCoindHomEquiv.{0} φ _ _).finrank_eq.trans ?_
  exact (Rep.homLinearEquiv _ _).finrank_eq

theorem coind_hom [Finite G] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Finite H] (B : Representation ℂ G W) :
    finrank ℂ ((coind φ ρ).IntertwiningMap B) =
    finrank ℂ (ρ.IntertwiningMap (B.comp φ)) := by
  rw [← ind_coind]
  refine (Rep.homLinearEquiv (Rep.ind φ (Rep.of ρ)) (Rep.of B)).finrank_eq.symm.trans ?_
  exact (Rep.indResHomEquiv.{0} φ _ _).finrank_eq.trans (Rep.homLinearEquiv _ _).finrank_eq

theorem mean_hom [Finite G] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (A : Representation ℂ G V) (B : Representation ℂ G W) :
    (finrank ℂ (A.IntertwiningMap B) : ℂ) =
      mean (fun g ↦ B.character g * A.character g⁻¹) := by
  let := Fintype.ofFinite G
  rw [hom_avg,average,mean_eq]

end BMSZ.Counting.Wreath
