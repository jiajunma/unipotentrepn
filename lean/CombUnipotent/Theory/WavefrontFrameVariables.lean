import CombUnipotent.Theory.WavefrontFrameLeibniz

/-! # Real coordinates for a moving section of the compact quotient -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

variable {ι κ : Type} (hp : Isotropic C P)
  (k : realRadical C P → C.compactGroup) (n : E → Chart (middle C P))

abbrev BranchDomain (C : ClassicalSpace V) (P : Submodule ℂ V) (E : Type) :=
  realRadical C P × E × realRadical C P

def FlagVelocity.At (a : FlagVelocity C P) (k : realRadical C P → C.compactGroup)
    (z : realRadical C P) : Prop :=
  DifferentiableAt ℝ (fun t ↦ compactMatrix (k t)) z ∧
    ∀ v, fderiv ℝ (fun t ↦ compactMatrix (k t)) z v =
      matrixMul (compactMatrix (k z)) (a.lift v).val

def slicePoint (p : BranchDomain C P E) : Chart V :=
  middleOperator hp (n p.2.1) + p.1.val

def sectionPoint (p : BranchDomain C P E) : Chart V :=
  compactConj (k p.2.2) (slicePoint hp n p)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem slice_translate (p : BranchDomain C P E) :
    chart.symm (slicePoint hp n p) ∈ hp.realTranslate (chart.symm (n p.2.1)) := by
  refine ⟨_,p.1.prop.1,p.1.prop.2,?_⟩
  change chart.symm (chart (hp.diagonal 0 _) + _) = _
  rw [map_add,LinearEquiv.symm_apply_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem section_operator (p : BranchDomain C P E) :
    chart.symm (sectionPoint hp k n p) = (k p.2.2).val.conj (chart.symm (slicePoint hp n p)) := by
  change chart.symm (chart _) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem slicePoint_diff {p : BranchDomain C P E} (hn : DifferentiableAt ℝ n p.2.1) :
    DifferentiableAt ℝ (slicePoint hp n) p :=
  (((LinearMap.toContinuousLinearMap ((middleOperator hp).restrictScalars ℝ)).differentiableAt.comp p
    (hn.comp p (differentiableAt_fst.comp p differentiableAt_snd))).add
    ((realRadical C P).subtypeL.differentiableAt.comp p differentiableAt_fst))

theorem slicePoint_deriv {p : BranchDomain C P E} (hn : DifferentiableAt ℝ n p.2.1)
    (v : BranchDomain C P E) :
    fderiv ℝ (slicePoint hp n) p v = middleOperator hp (fderiv ℝ n p.2.1 v.2.1) + v.1.val := by
  let L := LinearMap.toContinuousLinearMap ((middleOperator hp).restrictScalars ℝ)
  have he := ((L.hasFDerivAt.comp p (hn.hasFDerivAt.comp p
    (hasFDerivAt_fst.comp p hasFDerivAt_snd))).add
    ((realRadical C P).subtypeL.hasFDerivAt.comp p hasFDerivAt_fst)).fderiv
  exact congrArg (fun a : BranchDomain C P E →L[ℝ] Chart V ↦ a v) he

end BMSZ.Theory.WavefrontRow.Incidence.Germs
