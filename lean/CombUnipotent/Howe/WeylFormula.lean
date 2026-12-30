import CombUnipotent.Howe.WeylSign
import CombUnipotent.Annihilator.SimplePresentation
import CombUnipotent.Annihilator.WeightMoment

/-! # The finite Weyl alternant, including a rootless flag -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots) {ν : B.Weight} {M N : Fibre D.U}

theorem profile_equivalent (h : Equivalent M N) : R.profile M = R.profile N := by
  obtain ⟨e,he⟩ := h
  funext μ
  let S := B.spaceAt M (μ - R.rho)
  let T := B.spaceAt N (μ - R.rho)
  have hst : ∀ x, x ∈ S ↔ e x ∈ T := fun x ↦
    ⟨WeightSequence.on_weight (M := M) (N := N) e.toLinearMap he (μ-R.rho) x,
      WeightSequence.reflect_weight (M := M) (N := N) e.toLinearMap he (μ-R.rho) e.injective x⟩
  exact congrArg Nat.cast (LinearEquiv.finrank_eq (e.submoduleMap S) |>.trans
    (by
      have h : S.map e.toLinearMap = T := by
        ext y
        obtain ⟨x,rfl⟩ := e.surjective y
        rw [← hst]
        constructor
        · rintro ⟨v,hv,hx⟩
          exact (e.injective hx) ▸ hv
        · intro hx
          exact ⟨x,hx,rfl⟩
      rw [h]))

theorem quotient_support (hq : R.IsSimpleQuotient ν M) (hr : R.RegularWeight ν)
    (μ : B.Weight) (hm : ∀ w : R.weyl, μ ≠ w.val ν) :
    R.denominator (R.profile M) μ = 0 := by
  obtain ⟨I,Y,_,⟨Z⟩⟩ := R.full_existence
  rw [R.profile_equivalent (R.unique_quotient hq (Z.quotient ν))]
  exact Z.numerator_support hr hm

theorem quotient_top (hq : R.IsSimpleQuotient ν M) :
    R.denominator (R.profile M) ν = 1 := by
  obtain ⟨I,Y,_,⟨Z⟩⟩ := R.full_existence
  rw [R.profile_equivalent (R.unique_quotient hq (Z.quotient ν))]
  exact Z.numerator_top ν

theorem quotient_sign (hq : R.IsSimpleQuotient ν M) [FiniteDimensional ℂ M.V]
    (w : R.weyl) : R.denominator (R.profile M) (w.val ν) = R.wsign w := by
  obtain ⟨n,b,v,_,_,_,he⟩ := R.finite_basis_of_lowered R.lowered
    (δ := ν-R.rho) (M := M) (by rw [sub_add_cancel]; exact hq)
  have h : B.EigenBasis (M := M) b v := fun i ↦ (B.at_iff _ _ _).mpr fun H ↦ he H i
  rw [R.finite_sign h,R.quotient_top hq,mul_one]

variable [Fintype R.weyl]

def alternant (ν : B.Weight) : KGroup B.Weight :=
  ∑ w : R.weyl, R.wsign w • irrBasis B.Weight (w.val ν)

theorem finite_alternant (hq : R.IsSimpleQuotient ν M) [FiniteDimensional ℂ M.V]
    (hr : R.RegularWeight ν) : R.denominator (R.profile M) = ⇑(R.alternant ν) := by
  funext μ
  rw [alternant,sum_apply]
  by_cases h : ∃ w : R.weyl, μ = w.val ν
  · obtain ⟨w,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _),R.quotient_sign hq]
    · simp [B.delta]
    intro u _ hu
    rw [smul_apply,B.delta,ite_eq_right (fun e ↦ hu (R.regular_action ν hr e.symm)),smul_zero]
  push Not at h
  rw [R.quotient_support hq hr μ h]
  symm
  exact Finset.sum_eq_zero fun w _ ↦ by rw [smul_apply,B.delta,ite_eq_right (h w),smul_zero]

end Flag.Roots

end BMSZ.Counting.Continuation.AV
