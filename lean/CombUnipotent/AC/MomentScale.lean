import CombUnipotent.Classical.Howe
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Simultaneous normalization of the two quadratic moments -/

namespace BMSZ.AC.IdealTransfer
open BMSZ BMSZ.ClassicalSpace
open scoped Classical

/-- The fixed phase acts bijectively and changes both moments by the same sign. -/
theorem phase_joint {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    (P : ClassicalSpace V) (Q : ClassicalSpace W) :
  Function.Bijective (fun f : V →ₗ[ℂ] W ↦ phase P.d • f) ∧
    ∀ f : V →ₗ[ℂ] W, P.momentLeft Q (phase P.d • f) = P.d • P.momentLeft Q f ∧
      P.momentRight Q (phase P.d • f) = P.d • P.momentRight Q f := by
  have hc : phase P.d ≠ 0 := P.phase_ne_zero
  constructor
  · constructor
    · intro f g hfg
      have h := congrArg (fun h : V →ₗ[ℂ] W => (phase P.d)⁻¹ • h) hfg
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h
    · intro g
      refine ⟨(phase P.d)⁻¹ • g, ?_⟩
      simp only [smul_smul, mul_inv_cancel₀ hc, one_smul]
  · intro f
    constructor
    · unfold momentLeft
      simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
        P.phase_sq]
    · unfold momentRight
      simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
        P.phase_sq]

/-- Choose a single preimage for both scaled moments, including the scalar zero. -/
theorem pair_scale {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    (P : ClassicalSpace V) (Q : ClassicalSpace W) (c : ℂ) (f : V →ₗ[ℂ] W) :
  ∃ g : V →ₗ[ℂ] W, P.momentLeft Q g = c • P.momentLeft Q f ∧
    P.momentRight Q g = c • P.momentRight Q f := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  rw [sq] at hb
  refine ⟨b • f, ?_, ?_⟩
  · simp [momentLeft, map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hb]
  · simp [momentRight, map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hb]

end BMSZ.AC.IdealTransfer
