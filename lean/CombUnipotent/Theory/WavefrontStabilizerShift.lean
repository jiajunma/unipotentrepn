import CombUnipotent.Theory.WavefrontStabilizerCoordinates

/-! # The affine change in radical coordinates along the compact stabilizer -/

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

variable (hp : Isotropic C P)

def stabilizerMiddle (m : compactFix C P) : hp.adapted.space.realGroup :=
  realMiddleAction hp (compactFix_preserves m) m.prop

theorem stabilizer_shift (m : compactFix C P) {y : Chart (middle C P)}
    (hy : y ∈ realLie hp.adapted.space) :
    ∃ r : realRadical C P,
      compactConj m.val (middleOperator hp y) =
        middleOperator hp (groupConj (stabilizerMiddle hp m) y) + r.val := by
  let Y := chart.symm y
  have ht : hp.diagonal 0 Y ∈ hp.realTranslate Y :=
    ⟨0,(Levi.strict C P).zero_mem,fun x ↦ by simp,(add_zero _).symm⟩
  have hh := fixed_translate hp (Conjugate.of_preserves (compactFix_preserves m) _) m.prop hy ht
  obtain ⟨R,hr,hR,he⟩ := hh
  have h : chart R ∈ realRadical C P := by
    change chart.symm (chart R) ∈ Levi.strict C P ∧ C.IsReal (chart.symm (chart R))
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨hr,hR⟩
  refine ⟨⟨_,h⟩,?_⟩
  change compactConj m.val (chart (hp.diagonal 0 Y)) =
    middleOperator hp (chart ((stabilizerMiddle hp m).val.conj Y)) + chart R
  rw [compactConj_diagonal,he,map_add,middleOperator_eval]
  rfl

theorem planePoint_twist (k : C.compactGroup) (m : compactFix C P)
    {y : Chart (middle C P)} (hy : y ∈ realLie hp.adapted.space) :
    ∃ t : realRadical C P, ∀ r : realRadical C P,
      planePoint hp (k*m.val) y r =
        planePoint hp k (groupConj (stabilizerMiddle hp m) y) (t + radicalConj m r) := by
  obtain ⟨t,ht⟩ := stabilizer_shift hp m hy
  refine ⟨t,fun r ↦ ?_⟩
  rw [planePoint,planePoint,compactConj_mul,map_add,ht,Submodule.coe_add,radicalConj_val,add_assoc]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
