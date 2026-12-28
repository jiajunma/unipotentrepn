import CombUnipotent.Theory.WavefrontStabilizerCompact

/-! # The compact stabilizer preserves every radical Haar measure -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

attribute [local instance] compactFix_space

def radicalConj (k : compactFix C P) : realRadical C P ≃L[ℝ] realRadical C P :=
  let A := ((compactConj k.val).toLinearEquiv.toLinearMap.comp
    (realRadical C P).subtype).codRestrict _ (compactFix_strict k)
  (LinearEquiv.ofInjectiveEndo A
    (fun _ _ he ↦ Subtype.ext ((compactConj k.val).injective (congrArg Subtype.val he))))
    |>.toContinuousLinearEquiv

theorem radicalConj_val (k : compactFix C P) (x : realRadical C P) :
    (radicalConj k x).val = compactConj k.val x.val := rfl

theorem radicalConj_continuous (C : ClassicalSpace V) (P : Submodule ℂ V) :
    Continuous fun p : compactFix C P × realRadical C P ↦ radicalConj p.1 p.2 := by
  apply continuous_induced_rng.mpr
  exact ((compactConj_continuous C).comp (continuous_subtypeVal.comp continuous_fst)).clm_apply
    (continuous_subtypeVal.comp continuous_snd)

theorem radicalConj_haar (ν : Measure (realRadical C P)) [ν.IsAddHaarMeasure] (k : compactFix C P) :
    ν.map (radicalConj k) = ν := by
  refine compact_haar_map (radicalConj (C := C) (P := P)) ?_ ?_
    (radicalConj_continuous C P) ν k
  · intro x
    exact Subtype.ext (compactConj_one (C := C) x.val)
  intro u v x
  apply Subtype.ext
  exact compactConj_mul u.val v.val x.val

end BMSZ.Theory.WavefrontRow.Incidence.Germs
