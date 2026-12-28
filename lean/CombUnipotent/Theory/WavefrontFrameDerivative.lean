import CombUnipotent.Theory.WavefrontFrameVariables

/-! # The actual incidence differential in radical, middle and compact variables -/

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

variable {k n} {p : BranchDomain C P E} {a : FlagVelocity C P}

def sectionLast (C : ClassicalSpace V) (P : Submodule ℂ V) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BranchDomain C P E →L[ℝ] realRadical C P :=
  (ContinuousLinearMap.snd ℝ E _).comp (ContinuousLinearMap.snd ℝ _ _)

theorem sectionLast_diff (ha : a.At k p.2.2) :
    DifferentiableAt ℝ (fun t : BranchDomain C P E ↦ compactMatrix (k t.2.2)) p := by
  change DifferentiableAt ℝ ((fun z ↦ compactMatrix (k z)) ∘ sectionLast C P E) p
  exact DifferentiableAt.comp p ha.1 (sectionLast C P E).differentiableAt

theorem sectionPoint_diff (ha : a.At k p.2.2) (hn : DifferentiableAt ℝ n p.2.1) :
    DifferentiableAt ℝ (sectionPoint hp k n) p :=
  compactConj_differentiable (k := fun p : BranchDomain C P E ↦ k p.2.2)
    (X := slicePoint hp n) (sectionLast_diff ha) (slicePoint_diff hp n hn)

theorem sectionPoint_deriv (ha : a.At k p.2.2) (hn : DifferentiableAt ℝ n p.2.1)
    (v : BranchDomain C P E) :
    fderiv ℝ (sectionPoint hp k n) p v =
      compactConj (k p.2.2) (middleOperator hp (fderiv ℝ n p.2.1 v.2.1) + v.1.val +
        orbitDifferential (chart.symm (slicePoint hp n p)) (a.lift v.2.2).val) := by
  have hk : DifferentiableAt ℝ (fun t : BranchDomain C P E ↦ compactMatrix (k t.2.2)) p :=
    sectionLast_diff ha
  have he : fderiv ℝ (fun t : BranchDomain C P E ↦ compactMatrix (k t.2.2)) p v =
      matrixMul (compactMatrix (k p.2.2)) (a.lift v.2.2).val := by
    change fderiv ℝ ((fun z ↦ compactMatrix (k z)) ∘ sectionLast C P E) p v = _
    rw [fderiv_comp p (show DifferentiableAt ℝ (fun z ↦ compactMatrix (k z))
      (sectionLast C P E p) from ha.1) (sectionLast C P E).differentiableAt,
      (sectionLast C P E).fderiv,ContinuousLinearMap.comp_apply]
    exact ha.2 v.2.2
  unfold sectionPoint
  rw [compactConj_deriv (k := fun t : BranchDomain C P E ↦ k t.2.2) (X := slicePoint hp n) hk (slicePoint_diff hp n hn) v _ he,
    slicePoint_deriv hp n hn]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
