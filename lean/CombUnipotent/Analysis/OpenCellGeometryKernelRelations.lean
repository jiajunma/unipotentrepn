import CombUnipotent.Analysis.OpenCellGeometryKernelModel

/-! # Simultaneous lifts for arbitrarily many closed linear relations -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open Topology Filter

variable {F S I : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [AddCommGroup S] [Module ℂ S] [UniformSpace S]

def family (R : I → Submodule ℂ (F × S)) : Submodule ℂ (F × (I → S)) where
  carrier := {z | ∀ i, (z.1,z.2 i) ∈ R i}
  zero_mem' i := (R i).zero_mem
  add_mem' hx hy i := (R i).add_mem (hx i) (hy i)
  smul_mem' c _ hx i := (R i).smul_mem c (hx i)

namespace family
variable (R : I → Submodule ℂ (F × S))

def project : family R →L[ℂ] F :=
  (ContinuousLinearMap.fst ℂ _ _).comp (family R).subtypeL

def entry (i : I) : family R →L[ℂ] S :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℂ _ _).comp (family R).subtypeL)

theorem onto (hs : ∀ i x, ∃ y, (x,y) ∈ R i) : Function.Surjective (project R) := by
  intro x
  choose y hy using fun i ↦ hs i x
  exact ⟨⟨(x,y),hy⟩,rfl⟩

/-- Only finitely many restrictions enter a basic neighborhood even for
uncountably many charts. The total space need not itself be Fréchet. -/
theorem open_project (hs : ∀ i x, ∃ y, (x,y) ∈ R i)
    (ho : ∀ i, IsOpenMap (fun z : R i ↦ z.val.1)) : IsOpenMap (project R) := by
  classical
  apply IsOpenMap.of_nhds_le
  intro z U hU
  rw [Filter.mem_map,nhds_induced] at hU
  obtain ⟨V,hV,hU'⟩ := Filter.mem_comap.mp hU
  obtain ⟨B,hB,D,hD,hBD⟩ := mem_nhds_prod_iff.mp hV
  rw [nhds_pi] at hD
  obtain ⟨J,hJ,N,hN,hD'⟩ := Filter.mem_pi.mp hD
  have h (i : I) : ∀ᶠ x in 𝓝 z.val.1, ∃ y, (x,y) ∈ R i ∧ y ∈ N i := by
    let v : R i := ⟨(z.val.1,z.val.2 i),z.property i⟩
    have hv : {w : R i | w.val.2 ∈ N i} ∈ 𝓝 v :=
      (continuous_snd.comp continuous_subtypeVal).continuousAt (hN i)
    refine mem_of_superset ((ho i).image_mem_nhds hv) ?_
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨w.val.2,w.property,hw⟩
  have h' : ∀ᶠ x in 𝓝 z.val.1, ∀ i ∈ J, ∃ y, (x,y) ∈ R i ∧ y ∈ N i :=
    (eventually_all_finite hJ).mpr (fun i _ ↦ h i)
  change U ∈ 𝓝 z.val.1
  filter_upwards [hB,h'] with x hx hi
  have ht (i : I) : ∃ y, (x,y) ∈ R i ∧ (i ∈ J → y ∈ N i) := by
    by_cases hj : i ∈ J
    · obtain ⟨y,hy,hz⟩ := hi i hj
      exact ⟨y,hy,fun _ ↦ hz⟩
    · obtain ⟨y,hy⟩ := hs i x
      exact ⟨y,hy,fun hh ↦ (hj hh).elim⟩
  choose y hy hn using ht
  exact hU' (a := ⟨(x,y),hy⟩) (hBD ⟨hx,hD' hn⟩)

variable [IsUniformAddGroup F] [ContinuousSMul ℂ F] [CompleteSpace F]
  [FirstCountableTopology F] [T2Space F]
  [IsUniformAddGroup S] [ContinuousSMul ℂ S] [CompleteSpace S]
  [FirstCountableTopology S]

theorem open_of_closed (hs : ∀ i x, ∃ y, (x,y) ∈ R i)
    (hc : ∀ i, IsClosed (R i : Set (F × S))) : IsOpenMap (project R) := by
  apply open_project R hs
  intro i
  let L := (ContinuousLinearMap.fst ℂ F S).comp (R i).subtypeL
  have : FirstCountableTopology (R i) :=
    TopologicalSpace.firstCountableTopology_induced _ (F × S) Subtype.val
  have : CompleteSpace (R i) := (hc i).isComplete.completeSpace_coe
  have : IsUniformAddGroup (R i) := .comap (R i).toAddSubgroup.subtype
  have := frechet_baire F
  apply open_of_surjective L
  intro x
  obtain ⟨y,hy⟩ := hs i x
  exact ⟨⟨(x,y),hy⟩,rfl⟩

end family
end BMSZ.Analysis.OpenCell.Kernel
