import CombUnipotent.Theory.WavefrontTangentDifference

/-! # A bounded expression for each infinitesimal nilradical direction -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] groupTopology groupTopologicalGroup

def tangentProbe (r : realRadical C P) (g : C.realGroup) : Chart V :=
  matrixMul r.val (groupMatrix g) + matrixMul (groupMatrix g⁻¹) r.val

theorem tangentProbe_eq (r : realRadical C P) (g : C.realGroup) :
    tangentProbe r g =
      chart (chart.symm r.val * g.val.toLinearMap + (g⁻¹).val.toLinearMap * chart.symm r.val) := by
  simp only [tangentProbe,matrixMul,groupMatrix,map_add,LinearEquiv.symm_apply_apply]

theorem tangentProbe_one (r : realRadical C P) :
    tangentProbe r 1 = (2 : ℝ) • r.val := by
  rw [tangentProbe_eq,inv_one]
  change chart (chart.symm r.val * 1 + 1 * chart.symm r.val) = _
  rw [mul_one,one_mul,map_add,LinearEquiv.apply_symm_apply,two_smul]

theorem tangentProbe_continuous (r : realRadical C P) : Continuous (tangentProbe r) := by
  have h := (group_embedding C).continuous
  have hl := matrixMul_continuous.comp ((continuous_const (y := r.val)).prodMk h)
  have hr := matrixMul_continuous.comp ((h.comp continuous_inv).prodMk
    (continuous_const (y := r.val)))
  exact hl.add hr

def parabolicImage (C : ClassicalSpace V) (P : Submodule ℂ V) (X : Module.End ℂ V) :
    Submodule ℝ (Chart V) :=
  (parabolicLie C P).map (orbitDifferential X)

theorem tangentProbe_mem (r : realRadical C P) {g : C.realGroup}
    (hg : P.map g.val.toLinearMap = P) {t : ℝ} (ht : t ≠ 0)
    (he : groupConj g (chart X) = chart X + t • r.val) :
    tangentProbe r g ∈ parabolicImage C P X := by
  have h : t • tangentProbe r g ∈ parabolicImage C P X := by
    rw [tangentProbe_eq]
    refine ⟨_,parabolic_skew g hg,skew_difference _ _ _ ?_⟩
    rwa [LinearEquiv.apply_symm_apply]
  exact (Submodule.smul_mem_iff _ ht).mp h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
