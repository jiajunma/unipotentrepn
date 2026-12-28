import CombUnipotent.Theory.WavefrontStabilizerSlice

/-! # The compact stabilizer and its action on the real nilradical -/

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

abbrev compactFix (C : ClassicalSpace V) (P : Submodule ℂ V) :=
  (fixSpace P).subgroupOf C.compactGroup

omit [FiniteDimensional ℂ V] in
theorem compactFix_iff (P : Submodule ℂ V) (k : C.compactGroup) :
    k ∈ compactFix C P ↔ P.map k.val.toLinearMap = P := by
  constructor
  · intro h
    ext v
    rw [Submodule.mem_map_equiv]
    exact (fixSpace P).inv_mem (show k.val ∈ fixSpace P from h) v
  intro h x
  change k.val x ∈ P ↔ x ∈ P
  rw [← h,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,h]

theorem compactFix_space (C : ClassicalSpace V) (P : Submodule ℂ V) :
    CompactSpace (compactFix C P) := by
  have : T2Space (Submodule ℂ V) :=
    (Topology.IsEmbedding.induced projection_injective).t2Space
  have h : IsClosed (compactFix C P : Set C.compactGroup) := by
    have he : (compactFix C P : Set C.compactGroup) = {k | P.map k.val.toLinearMap = P} :=
      Set.ext (compactFix_iff P)
    rw [he]
    exact isClosed_eq (compact_flag_continuous C P) continuous_const
  exact isCompact_iff_compactSpace.mp h.isCompact

omit [FiniteDimensional ℂ V] in
theorem compactFix_preserves (k : compactFix C P) : Preserves C C k.val.val :=
  ⟨rfl,rfl,k.val.prop.1.1,k.val.prop.1.2⟩

theorem compactFix_strict (k : compactFix C P) (x : realRadical C P) :
    compactConj k.val x.val ∈ realRadical C P := by
  have h := compactConj_real k.val ⟨_,radical_lie x.prop⟩
  have hf : k.val.val.symm ∈ fixSpace P := (fixSpace P).inv_mem k.prop
  refine ⟨⟨h.skew,fun v hv ↦ ?_,fun v hv ↦ ?_⟩,h.real⟩
  · change chart.symm (chart _) v = 0
    rw [LinearEquiv.symm_apply_apply]
    change k.val.val (chart.symm x.val (k.val.val.symm v)) = 0
    rw [x.prop.1.2.1 _ ((hf v).mpr hv),map_zero]
  change chart.symm (chart _) v ∈ P
  rw [LinearEquiv.symm_apply_apply]
  exact (k.prop _).mpr (x.prop.1.2.2 _ (fixed_perp (compactFix_preserves k).symm hf hv))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
