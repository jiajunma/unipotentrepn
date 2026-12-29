import CombUnipotent.Analysis.ThetaFock
import CombUnipotent.Analysis.ThetaFiltration
import CombUnipotent.Analysis.NativeTheta
import CombUnipotent.Analysis.IntegralCycleFamilyRecognition

/-! # The full lift on the summand with the required covering character -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open BMSZ.Analysis.SectionTen.Moment Cycle.Stabilizer.FamilyBounds PolynomialImage
open BMSZ.ClassicalSpace.PolarOrbit Symplectic Heisenberg QuotientDual
open StarExact.Decay
attribute [local instance] dk_compact dk_count dk_right dk_inv dk_finite dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}

/-- The character acting on the Gaussian line, evaluated on the source compact. -/
def sourceCharacter : A.native.K →* ℂ :=
  (src S A).vacuum.comp (compact P.source.standard.line)

theorem character_action (k : A.native.K) :
    (P.ω.atPoint (1,k.val)).op (Vacuum.vector P.dim) =
      P.sourceCharacter k • Vacuum.vector P.dim :=
  (agreement P.target.standard.line P.source.standard.line P.normalized).src_vac k

theorem real_source : RealMatrix (src S A) (compact P.source.standard.line) := by
  refine ⟨src_covers P.source.standard.line S, fun k ↦ k.prop,
    (Weak.real_shared P.source).continuous, ?_⟩
  have hv : Continuous fun y : A.native.K ↦ P.ω.vacuum (1,y.val) :=
    (P.ω.coeff_continuous _ _).comp (continuous_const.prodMk continuous_subtypeVal)
  refine hv.congr fun k ↦ ?_
  change P.ω.vacuum (1,k.val) = P.sourceCharacter k
  rw [Oscillator.vacuum_eq, P.character_action, pairing_wave, map_smul, inner_smul_right,
    ← pairing_wave, Heisenberg.unit, mul_one]

/-- Compatibility is imposed on the actual defining kernel. -/
def Compatible (π : A.G →* (E →L[ℂ] E)) : Prop :=
  ∀ k : A.native.K, A.native.cover.proj k.val = 1 → ∀ x, P.sourceCharacter k • π k.val x = x

theorem factors (h : P.Compatible π) :
    Factors (src S A) (compact P.source.standard.line) A.native.K.subtype π := by
  intro k l e x _
  have he : A.native.cover.proj k.val = A.native.cover.proj l.val :=
    A.matrix.rep.injective (Subtype.ext e)
  have hk := h (l⁻¹*k) (by rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, he,
    inv_mul_cancel]) x
  change P.sourceCharacter k • π k.val x = P.sourceCharacter l • π l.val x
  calc
    _ = P.sourceCharacter (l*(l⁻¹*k)) • π (l*(l⁻¹*k)).val x := by rw [mul_inv_cancel_left]
    _ = P.sourceCharacter l • π l.val (P.sourceCharacter (l⁻¹*k) • π (l⁻¹*k).val x) := by
      rw [map_mul P.sourceCharacter, Subgroup.coe_mul, map_mul π, map_smul, mul_smul]
      rfl
    _ = _ := by rw [hk]

theorem good_compatible [PolynormableSpace ℂ E] [T2Space E] (a : CasselmanWallach P.source π)
    (h : P.Compatible π) :
    ∃ L, Layers.Good (S.native.paths P.target.finite) S.native.K.subtype (full P.ω π) L := by
  have := a.count
  have := separating (X := E)
  obtain ⟨F, g⟩ := a.good
  have hu := a.toSmoothModerate.admits
  have he := graded_extension g P.real_source hu (A.native.paths_linear P.source.finite)
    (fun D k z x ↦ A.native.covariance P.source.finite D a.strong k z x) (P.factors h)
  exact SmoothTheta.filtered P.target P.source P.model P.normalized hu g he a.admissible

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
