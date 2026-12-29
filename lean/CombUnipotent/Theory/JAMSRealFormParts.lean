import CombUnipotent.Theory.JAMSNativeOperator

/-! # Conjugation and separation of the two real parts -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator

theorem real_parts_inj {V : Type} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V) {X Y U W :
    Module.End ℂ V} (hx : X ∈ real C) (hy : Y ∈ real C) (hu : U ∈ real C) (hw : W ∈ real C) (e : X
    + Complex.I • Y = U + Complex.I • W) :
    X = U ∧ Y = W := by
  have hX : C.sigma X = X := (C.sigma_eq_iff X).mpr hx.2
  have hY : C.sigma Y = Y := (C.sigma_eq_iff Y).mpr hy.2
  have hU : C.sigma U = U := (C.sigma_eq_iff U).mpr hu.2
  have hW : C.sigma W = W := (C.sigma_eq_iff W).mpr hw.2
  have e' : X - Complex.I • Y = U - Complex.I • W := by
    simpa only [sigma_add, C.sigma_smul, hX, hY, hU, hW, Complex.conj_I,
      neg_smul, sub_eq_add_neg] using congrArg C.sigma e
  have hsum : X + X = U + U := by
    calc
      X + X = (X + Complex.I • Y) + (X - Complex.I • Y) := by abel
      _ = (U + Complex.I • W) + (U - Complex.I • W) := by rw [e, e']
      _ = U + U := by abel
  have h2 : (2 : ℂ) • X = (2 : ℂ) • U := by
    simpa only [two_smul ℂ] using hsum
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hXU : X = U := by
    have h := congrArg (fun Z : Module.End ℂ V => (2 : ℂ)⁻¹ • Z) h2
    simpa only [smul_smul, inv_mul_cancel₀ htwo, one_smul] using h
  refine ⟨hXU, ?_⟩
  have e2 := e
  rw [← hXU] at e2
  have hIY : Complex.I • Y = Complex.I • W := add_left_cancel e2
  have h := congrArg (fun Z : Module.End ℂ V => Complex.I⁻¹ • Z) hIY
  simpa only [smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul] using h

theorem real_half_sum {V : Type} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V) {A :
    Module.End ℂ V} (ha : A ∈ C.g) :
    (2 : ℂ)⁻¹ • (A + C.sigma A) ∈ real C := by
  refine ⟨C.g.smul_mem _ (C.g.add_mem ha (C.sigma_mem_g ha)), ?_⟩
  apply (C.sigma_eq_iff _).mp
  have h2 : conj (2 : ℂ) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one]
  have hhalf : conj ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, h2]
  rw [C.sigma_smul, hhalf, sigma_add, C.sigma_sq, add_comm (C.sigma A) A]

theorem real_half_difference {V : Type} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V) {A :
    Module.End ℂ V} (ha : A ∈ C.g) :
    (2 : ℂ)⁻¹ • (Complex.I • (C.sigma A - A)) ∈ real C := by
  refine ⟨C.g.smul_mem _ (C.g.smul_mem _ (C.g.sub_mem (C.sigma_mem_g ha) ha)), ?_⟩
  apply (C.sigma_eq_iff _).mp
  have h2 : conj (2 : ℂ) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one]
  have hhalf : conj ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, h2]
  rw [C.sigma_smul, hhalf, C.sigma_smul, sigma_sub C, C.sigma_sq,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

theorem half_sum_difference {V : Type} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V) (A :
    Module.End ℂ V) :
    (2 : ℂ)⁻¹ • (A + C.sigma A) + Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • (C.sigma A - A))) = A := by
  rw [smul_comm Complex.I ((2 : ℂ)⁻¹),
      smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul,
      ← smul_add]
  rw [show A + C.sigma A + -(C.sigma A - A) = A + A by abel,
      ← two_smul ℂ A, inv_smul_smul₀ two_ne_zero]

end BMSZ.Theory.Paper.JAMS.Family
