import CombUnipotent.Theory.WavefrontBranchOrbit
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # A small real conjugator exists for every nearby point in one real orbit -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem groupConj_preserves (g : C.realGroup) (x : Chart V) :
    Conjugate C C (chart.symm x) (chart.symm (groupConj g x)) g.val := by
  rw [groupConj,LinearEquiv.symm_apply_apply]
  exact Conjugate.of_preserves ⟨rfl,rfl,g.prop.1,g.prop.2⟩ _

theorem groupConj_stratum (g : C.realGroup) (z : RealClasses C zs) (x : stratum z) :
    groupConj g x.val ∈ stratum z := by
  obtain ⟨hx,hc,he⟩ := x.prop
  have hg := groupConj_preserves g x.val
  have hr : RealOrbit C (chart.symm x.val) (chart.symm (groupConj g x.val)) := ⟨_,hg⟩
  have hc' : HasColumns (chart.symm (groupConj g x.val)) zs :=
    fun i ↦ (hr.ranks i).symm.trans (hc i)
  refine ⟨hg.realElement hx,hc',?_⟩
  exact ((RealClasses.ofMatrix_eq _ _ _ _).mpr ⟨_,g.prop,hg.act⟩).symm.trans he

theorem orbit_lift_at {G H : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SigmaCompactSpace G] [TopologicalSpace H]
    [LocallyCompactSpace H] [T2Space H] {S : Set H} (hS : IsLocallyClosed S)
    (A : G → H → H) (he : ∀ x, A 1 x = x) (hm : ∀ g h x, A (g*h) x = A g (A h x))
    (hs : ∀ g (x : S), A g x.val ∈ S)
    (hc : Continuous (fun p : G × H ↦ A p.1 p.2))
    (ht : ∀ u v : S, ∃ g, A g u.val = v.val)
    (x : S) {W : Set G} (hw : W ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 x.val, y ∈ S → ∃ g ∈ W, A g x.val = y := by
  let := hS.locallyCompactSpace
  let a : MulAction G S := {
    smul g y := ⟨_,hs g y⟩
    one_smul y := Subtype.ext (he y.val)
    mul_smul g h y := Subtype.ext (hm g h y.val) }
  have : ContinuousSMul G S := by
    constructor
    apply continuous_induced_rng.mpr
    change Continuous fun p : G × S ↦ A p.1 p.2.val
    exact hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have : MulAction.IsPretransitive G S := by
    constructor
    intro u v
    obtain ⟨g,hg⟩ := ht u v
    exact ⟨g,Subtype.ext hg⟩
  have ho := (isOpenMap_smul_of_sigmaCompact (G := G) x).image_mem_nhds hw
  simp only [one_smul] at ho
  rw [← eventually_nhdsWithin_iff,← eventually_nhds_subtype_iff]
  exact Eventually.mono ho fun y ⟨g,hg,h⟩ ↦ ⟨g,hg,congrArg Subtype.val h⟩

attribute [local instance] groupTopology groupTopologicalGroup group_sigmaCompact

theorem orbit_lift {z : RealClasses C zs} (x : stratum z)
    {W : Set C.realGroup} (hw : W ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 x.val, y ∈ stratum z → ∃ g ∈ W, groupConj g x.val = y := by
  refine orbit_lift_at (stratum_locally_closed z) (groupConj (C := C))
    groupConj_one groupConj_mul (fun g ↦ groupConj_stratum g z)
    (groupConj_continuous C) ?_ x hw
  intro u v
  obtain ⟨hu,hU,h₁⟩ := u.prop
  obtain ⟨hv,hV,h₂⟩ := v.prop
  obtain ⟨e,he,h⟩ := (RealClasses.ofMatrix_eq _ _ _ _).mp (h₁.trans h₂.symm)
  refine ⟨⟨e,he⟩,?_⟩
  change chart (e.conj (chart.symm u.val)) = v.val
  rw [conj_eq.mpr h,LinearEquiv.apply_symm_apply]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
