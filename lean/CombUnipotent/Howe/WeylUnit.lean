import CombUnipotent.Howe.WeylTrace
import CombUnipotent.Annihilator.FaithfulGenerator

/-! # The denominator identity from the genuine trivial module -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots)

theorem rho_pos (a : R.positive) : 0 < (R.rho (R.coroot a.val)).re := by
  have h := R.positive_sum_pair a
  simp only [rho,LinearMap.smul_apply,smul_eq_mul]
  rw [show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num,Complex.re_ofReal_mul]
  exact mul_pos (by norm_num) (by linarith)

theorem rho_regular : R.RegularWeight R.rho := by
  intro a ha e
  have h := R.rho_pos ⟨a,ha⟩
  exact h.ne' (congrArg Complex.re e)

abbrev unitFibre (D : LieData) : Fibre D.U where
  V := ℂ
  d := (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp D.augmentation

theorem unit_apply (u : D.U) (x : ℂ) :
    (unitFibre D).d u x = D.augmentation u * x := rfl

theorem unit_quotient : R.IsSimpleQuotient R.rho (unitFibre D) := by
  refine ⟨⟨inferInstance,?_⟩,1,one_ne_zero,?_,?_⟩
  · intro S _
    exact eq_bot_or_eq_top S
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change (unitFibre D).d _ 1 = 0
    rw [unit_apply,map_sub,D.augment_gen,D.augmentation.commutes,sub_self]
    simp
  · intro x
    exact ⟨algebraMap ℂ _ x,by rw [unit_apply,D.augmentation.commutes,mul_one]; rfl⟩

theorem unit_profile (μ : B.Weight) :
    R.profile (unitFibre D) μ = if μ = R.rho then 1 else 0 := by
  let b : Basis (Fin 1) ℂ (unitFibre D).V := Basis.singleton (Fin 1) ℂ
  have he : B.EigenBasis (M := unitFibre D) b (fun _ ↦ 0) := by
    intro i H
    rw [unit_apply,D.augment_gen,zero_mul,LinearMap.zero_apply,zero_smul]
  rw [profile,finite_weight_count he,Multiset.count_map,← Finset.filter_val,Finset.card_val,
    Finset.card_filter,Fin.sum_univ_one]
  simp only [sub_eq_zero]
  split <;> simp

theorem weyl_denominator [Fintype R.weyl] :
    R.denominator (irrBasis B.Weight R.rho) = ⇑(R.alternant R.rho) := by
  have e : (⇑(irrBasis B.Weight R.rho) : B.Weight → ℂ) = R.profile (unitFibre D) :=
    funext fun μ ↦ (B.delta _ _).trans (R.unit_profile μ).symm
  rw [e]
  exact R.finite_alternant R.unit_quotient R.rho_regular

end Flag.Roots

end BMSZ.Counting.Continuation.AV
