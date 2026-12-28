import CombUnipotent.Theory.MixedBoundNormalGrowth

/-! # Trace-dual coordinates on the full classical Lie algebra -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (C : ClassicalSpace V)


theorem trace_pairing : (matrixPair C.g).Nondegenerate := by
  have hr (A : C.g) (h : ∀ B, matrixPair C.g B A = 0) : A = 0 := by
    apply Subtype.ext
    change A.val = 0
    by_contra hn
    have hm := C.theta_mem_g (C.sigma_mem_g A.prop)
    have hneg := C.trace_cartan_neg A.prop hn
    rw [show LinearMap.trace ℂ V (C.theta (C.sigma A.val) * A.val) = 0 from h ⟨_,hm⟩,
      Complex.zero_re] at hneg
    exact lt_irrefl _ hneg
  refine ⟨fun A h ↦ hr A fun B ↦ ?_,hr⟩
  change LinearMap.trace ℂ V (B.val * A.val) = 0
  rw [LinearMap.trace_mul_comm]
  exact h B

theorem trace_dual (a : Coordinate V) :
    ∃ y ∈ C.g, ∀ x ∈ C.g, LinearMap.trace ℂ V (y*x) = a x := by
  let u := (matrixPair C.g).toDual (trace_pairing C)
  refine ⟨_,(u.symm (a.comp C.g.subtype)).prop,fun x hx ↦ ?_⟩
  exact LinearMap.BilinForm.apply_toDual_symm_apply
    (B := matrixPair C.g) (hB := trace_pairing C) (a.comp C.g.subtype) ⟨x,hx⟩

omit [FiniteDimensional ℂ V] in
theorem real_span (U : Submodule ℂ (End ℂ V))
    (h : ∀ x ∈ real C, x ∈ U) : C.g ≤ U := by
  intro x hx
  have h₁ : x + C.sigma x ∈ U := by
    apply h
    refine ⟨C.g.add_mem hx (C.sigma_mem_g hx),(C.sigma_eq_iff _).mp ?_⟩
    rw [sigma_add,C.sigma_sq,add_comm]
  have h₂ : x - C.sigma x ∈ U := by
    apply (U.smul_mem_iff Complex.I_ne_zero).mp
    apply h
    refine ⟨C.g.smul_mem _ (C.g.sub_mem hx (C.sigma_mem_g hx)),(C.sigma_eq_iff _).mp ?_⟩
    rw [C.sigma_smul,sigma_sub,C.sigma_sq,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  apply (U.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
  rw [two_smul,show x+x = x+C.sigma x+(x-C.sigma x) by abel]
  exact U.add_mem h₁ h₂

end BMSZ.Theory.MixedBound
