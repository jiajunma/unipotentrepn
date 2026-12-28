import CombUnipotent.Theory.WavefrontPatchCompact

/-! # Recovering all coordinates over a given compact flag -/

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

def readAt (k : C.compactGroup) (x : Chart V) : Chart (middle C P) :=
  middleRead hp (compactConj k⁻¹ x)

theorem readAt_continuous :
    Continuous fun p : C.compactGroup × Chart V ↦ readAt hp p.1 p.2 :=
  (middleRead hp).continuous_of_finiteDimensional.comp
    (((compactConj_continuous C).comp (continuous_inv.comp continuous_fst)).clm_apply continuous_snd)

theorem readAt_planePoint (k : C.compactGroup) (y : Chart (middle C P)) (r : realRadical C P) :
    readAt hp k (planePoint hp k y r) = y := by
  rw [readAt,planePoint,← compactConj_mul,inv_mul_cancel,compactConj_one]
  let T := hp.diagonal 0 (chart.symm y) + chart.symm r.val
  have ht : T ∈ hp.realTranslate (chart.symm y) := ⟨_,r.prop.1,r.prop.2,rfl⟩
  have hm := middleRead_slice hp ht
  rw [show T = hp.diagonal 0 (chart.symm y) + chart.symm r.val from rfl,map_add,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at hm
  exact hm

theorem planePoint_resolve (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    (k : C.compactGroup) {x : Chart V} (hq : flagOf P k ∈ flags hp N (chart.symm x)) :
    readAt hp k x ∈ stratum (RealClasses.ofMatrix hN hn) ∧
      ∃ r, planePoint hp k (readAt hp k x) r = x := by
  let g : C.realGroup := ⟨(k⁻¹).val,(k⁻¹).prop.1⟩
  have hh := flag_transport hp (groupConj_preserves g x) hq
  have h : (flagOf P k).map g.val.toLinearMap = P := by
    ext v
    rw [flagOf,Submodule.mem_map_equiv,Submodule.mem_map_equiv]
    change k.val.symm (k.val v) ∈ P ↔ v ∈ P
    rw [LinearEquiv.symm_apply_apply]
  rw [h] at hh
  obtain ⟨Y,hy,ht⟩ := fixed_flag hp hN hh
  have h₀ : chart (chart.symm (groupConj g x)) = compactConj k⁻¹ x := by
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have he := middleRead_slice hp ht
  rw [h₀] at he
  rw [readAt,he]
  constructor
  · have hc : HasColumns Y ys := fun i ↦ (RealOrbit.ranks hy i).symm.trans (hn i)
    obtain ⟨a,ha⟩ := hy
    change ∃ hr : RealElement _ (chart.symm (chart Y)), ∃ ht : HasColumns _ _, _
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨ha.realElement hN,hc,((RealClasses.ofMatrix_eq _ _ _ _).mpr
      ⟨a,⟨ha.form,ha.real⟩,ha.act⟩).symm⟩
  obtain ⟨R,hR,hr,e⟩ := ht
  have hv : chart R ∈ realRadical C P := by
    change chart.symm (chart R) ∈ Levi.strict C P ∧ C.IsReal (chart.symm (chart R))
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨hR,hr⟩
  refine ⟨⟨_,hv⟩,?_⟩
  rw [e,map_add] at h₀
  change compactConj k (middleOperator hp (chart Y) + chart R) = _
  rw [middleOperator_eval,h₀,← compactConj_mul,mul_inv_cancel,compactConj_one]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
