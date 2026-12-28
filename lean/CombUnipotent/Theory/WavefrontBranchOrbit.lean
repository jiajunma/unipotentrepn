import CombUnipotent.Theory.WavefrontBranchClosed
import CombUnipotent.Theory.WavefrontBranchRank
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Local closedness of the orbit and the real group action -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem stratum_locally_closed (z : RealClasses C zs) : IsLocallyClosed (stratum z) := by
  have hr : closure (stratum z) ⊆ (realLie C : Set (Chart V)) :=
    closure_minimal (by rintro _ ⟨h,_,_⟩;exact h) (realLie C).isClosed_of_finiteDimensional
  refine ⟨interior (window z),closure (stratum z),isOpen_interior,isClosed_closure,?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_,subset_closure hx⟩
    obtain ⟨ht,hc,rfl⟩ := hx
    have h : window (RealClasses.ofMatrix ht hc) ∈ 𝓝 (chart (chart.symm x)) := isolate ht hc
    rwa [LinearEquiv.apply_symm_apply] at h
  exact fun hx ↦ interior_subset hx.1 (hr hx.2) (stratum_closure_below hx.2)

def groupConj (g : C.realGroup) (x : Chart V) : Chart V :=
  chart (g.val.conj (chart.symm x))

theorem groupConj_one (x : Chart V) : groupConj (1 : C.realGroup) x = x :=
  chart.apply_symm_apply x

theorem groupConj_mul (g h : C.realGroup) (x : Chart V) :
    groupConj (g*h) x = groupConj g (groupConj h x) := by
  rw [groupConj,groupConj,groupConj,LinearEquiv.symm_apply_apply]
  rfl

theorem groupConj_matrix (g : C.realGroup) (x : Chart V) :
    groupConj g x = matrixMul (matrixMul (groupMatrix g) x) (groupMatrix g⁻¹) := by
  obtain ⟨X,rfl⟩ := chart.surjective x
  rw [groupConj,LinearEquiv.symm_apply_apply,groupMatrix,groupMatrix,
    matrixMul_apply,matrixMul_apply]
  rfl

attribute [local instance] groupTopology groupTopologicalGroup

theorem group_sigmaCompact (C : ClassicalSpace V) : SigmaCompactSpace C.realGroup :=
  (show IsClosedEmbedding (groupMatrix (C := C)) from
    ⟨group_embedding C,group_range_closed C⟩).sigmaCompactSpace

theorem groupConj_continuous (C : ClassicalSpace V) :
    Continuous fun p : C.realGroup × Chart V ↦ groupConj p.1 p.2 := by
  have hk := (group_embedding C).continuous
  have hu := matrixMul_continuous.comp ((hk.comp continuous_fst).prodMk
    (continuous_snd (Y := Chart V)))
  have hv := matrixMul_continuous.comp
    (hu.prodMk (hk.comp (continuous_inv.comp continuous_fst)))
  simpa only [Function.comp_def,Function.uncurry,groupConj_matrix] using hv

end BMSZ.Theory.WavefrontRow.Incidence.Germs
