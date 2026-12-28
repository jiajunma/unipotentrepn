import CombUnipotent.Theory.SiegelPowersTurn

/-! # A missing line for each creation direction in a deficient grade -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open SiegelCircle
open Analysis.Polar.Conjugacy Inactive

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} [FiniteDimensional ℂ W]

theorem kernel {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (f : Fock.P P →ₗ[ℂ] U) (h : finrank ℂ U < P.gradingSignature.1) :
    ∃ x : Fock.P P, P.h x x = 1 ∧ f x = 0 := by
  have hn : ¬ Function.Injective f :=
    fun e ↦ (not_le.mpr h) (LinearMap.finrank_le_finrank_of_injective e)
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.ker_eq_bot.mp hn)
  obtain ⟨c,_,h⟩ := scale_unit P (show x.val ≠ 0 from fun e ↦ hx' (Subtype.ext e))
  refine ⟨c • x,h,?_⟩
  rw [map_smul,show f x = 0 from hx,smul_zero]

variable (hd : P.IsHoweDual Q) (hp : P.d = -1) {w : V →ₗ[ℂ] W} (hw : w ∈ P.creation Q)
include hd hw

theorem first_grade (h : Q.gradingSignature.1 < P.gradingSignature.1) :
    ∃ x : Fock.P P, P.h x x = 1 ∧ w x = 0 := by
  let f : Fock.P P →ₗ[ℂ] Fock.P Q :=
    (w.comp (Fock.P P).subtype).codRestrict _ fun x ↦ Fock.mem_P.mpr
      (by change Q.S (w x) = w x; rw [intertwines hd hw,grade_eigen])
  obtain ⟨x,hx,hf⟩ := kernel f h
  exact ⟨x,hx,congrArg Subtype.val hf⟩

include hp
theorem second_grade (h : Q.gradingSignature.2 < P.gradingSignature.1) :
    ∃ x : Fock.P P, P.h x x = 1 ∧ w (P.J x) = 0 := by
  have hq : Q.d = 1 := by rw [hd.d_eq,hp,neg_neg]
  let f : Fock.P P →ₗ[ℂ] W :=
    { toFun := fun x ↦ Q.J (w (P.J x))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have he (x) : f x ∈ Fock.N Q := by
    apply Fock.mem_N.mpr
    have hm := Q.J_S (w (P.J x))
    rw [hq,one_smul,intertwines hd hw,conjugate_eigen P hp,map_neg,map_neg] at hm
    exact hm.symm
  obtain ⟨x,hx,hf⟩ := kernel (f.codRestrict _ he) h
  refine ⟨x,hx,Q.J_injective ?_⟩
  rw [map_zero]
  exact congrArg Subtype.val hf

end BMSZ.Theory.SiegelPowers
