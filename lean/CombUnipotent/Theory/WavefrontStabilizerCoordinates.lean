import CombUnipotent.Theory.WavefrontStabilizerHaar

/-! # The incidence point at a compact representative -/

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

def planePoint (k : C.compactGroup) (y : Chart (middle C P)) (r : realRadical C P) : Chart V :=
  compactConj k (middleOperator hp y + r.val)

theorem planePoint_continuous :
    Continuous fun p : C.compactGroup × Chart (middle C P) × realRadical C P ↦
      planePoint hp p.1 p.2.1 p.2.2 :=
  ((compactConj_continuous C).comp continuous_fst).clm_apply
    (((middleOperator hp).continuous_of_finiteDimensional.comp (continuous_fst.comp continuous_snd)).add
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))

theorem planePoint_eq (k : C.compactGroup) (y : Chart (middle C P)) (r : realRadical C P) :
    planePoint hp k y r = base hp (y,productVariables C P (k,r)) := by
  change compactConj k (middleOperator hp y + r.val) =
    chart (k.val.conj (hp.diagonal 0 (chart.symm y) + chart.symm r.val))
  change chart (k.val.conj (chart.symm (chart (hp.diagonal 0 _) + r.val))) = _
  rw [map_add,LinearEquiv.symm_apply_apply]

theorem planePoint_fibre (k : C.compactGroup) {y : Chart (middle C P)}
    (hy : RealOrbit hp.adapted.space N (chart.symm y)) (r : realRadical C P) :
    P.map k.val.toLinearMap ∈ flags hp N (chart.symm (planePoint hp k y r)) := by
  rw [planePoint_eq]
  exact in_fibre hp (y,productVariables C P (k,r)) hy

theorem planePoint_unique (k : C.compactGroup) {y z : Chart (middle C P)}
    {r s : realRadical C P} (he : planePoint hp k y r = planePoint hp k z s) :
    y = z ∧ r = s := by
  have h := (compactConj k).injective he
  have e (x : Chart (middle C P)) (r : realRadical C P) :
      middleRead hp (middleOperator hp x + r.val) = x := by
    let T := hp.diagonal 0 (chart.symm x) + chart.symm r.val
    have ht : T ∈ hp.realTranslate (chart.symm x) := ⟨_,r.prop.1,r.prop.2,rfl⟩
    have hm := middleRead_slice hp ht
    rw [show T = hp.diagonal 0 (chart.symm x) + chart.symm r.val from rfl,map_add,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at hm
    exact hm
  have h' := congrArg (middleRead hp) h
  rw [e,e] at h'
  subst z
  exact ⟨rfl,Subtype.ext (add_left_cancel h)⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
