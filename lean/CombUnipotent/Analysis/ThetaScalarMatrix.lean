import CombUnipotent.Analysis.ThetaScalarDerivative
import CombUnipotent.Analysis.ThetaCompatible
import CombUnipotent.Howe.Grades

/-!
# Both vacuum characters on a normalized classical dual pair

The inverse compact matrices acting on polynomial functions cover
the full compact subgroups, including the disconnected cases.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open BMSZ.Analysis.SectionTen.Moment Cycle.Stabilizer.FamilyBounds PolynomialImage
open BMSZ.ClassicalSpace Symplectic Heisenberg

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

def targetCharacter : S.native.K →* ℂ :=
  (tgt S A).vacuum.comp (compact P.target.standard.line)

theorem target_character_action (k : S.native.K) :
    (P.ω.atPoint (k.val,1)).op (Vacuum.vector P.dim) =
      P.targetCharacter k • Vacuum.vector P.dim :=
  (agreement P.target.standard.line P.source.standard.line P.normalized).tgt_vac k

theorem continuous_sourceCharacter : Continuous P.sourceCharacter :=
  P.real_source.vacuum

theorem continuous_targetCharacter : Continuous P.targetCharacter := by
  have hv : Continuous fun y : S.native.K ↦ P.ω.vacuum (y.val,1) :=
    (P.ω.coeff_continuous _ _).comp (continuous_subtypeVal.prodMk continuous_const)
  refine hv.congr fun k ↦ ?_
  rw [Oscillator.vacuum_eq, P.target_character_action, pairing_wave, map_smul, inner_smul_right,
    ← pairing_wave, Heisenberg.unit, mul_one]

def sourceVariables (k : A.native.K) : Module.End ℂ (S.V →ₗ[ℂ] A.V) :=
  (howeAction (1,(src S A).rep (compact P.source.standard.line k)⁻¹)).toLinearMap

def targetVariables (k : S.native.K) : Module.End ℂ (S.V →ₗ[ℂ] A.V) :=
  (howeAction ((tgt S A).rep (compact P.target.standard.line k)⁻¹,1)).toLinearMap

theorem sourceVariables_cover : A.space.postHowe S.V ⊆ Set.range P.sourceVariables := by
  rintro _ ⟨k,rfl⟩
  obtain ⟨y,h⟩ := src_covers P.source.standard.line S k.val⁻¹
    (A.space.compactGroup.inv_mem k.prop)
  refine ⟨y,?_⟩
  rw [sourceVariables,map_inv,h,inv_inv]

theorem targetVariables_cover : S.space.preHowe A.V ⊆ Set.range P.targetVariables := by
  rintro _ ⟨k,rfl⟩
  obtain ⟨y,h⟩ := tgt_covers P.target.standard.line A k.val⁻¹
    (S.space.compactGroup.inv_mem k.prop)
  change (tgt S A).rep (compact P.target.standard.line y) = k.val⁻¹ at h
  refine ⟨y,?_⟩
  rw [targetVariables,map_inv,h,inv_inv]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
