import CombUnipotent.Theory.WavefrontBranchFlags

/-! # An open flag neighbourhood isolating one translate of a finite fibre -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] groupTopology groupTopologicalGroup group_sigmaCompact flagTopology

theorem flag_near (C : ClassicalSpace V) (Q : Submodule ℂ V)
    {U : Set (Submodule ℂ V)} (h : U ∈ 𝓝 Q) :
    ∀ᶠ g : C.realGroup in 𝓝 1, Q.map g.val.toLinearMap ∈ U := by
  have e : Q.map (1 : C.realGroup).val.toLinearMap = Q := by
    ext v
    rw [Submodule.mem_map_equiv]
    rfl
  have h₁ : U ∈ 𝓝 (Q.map (1 : C.realGroup).val.toLinearMap) := by rwa [e]
  exact (real_flag_continuous C Q).continuousAt.preimage_mem_nhds h₁

theorem flag_separate (C : ClassicalSpace V) {S : Set (Submodule ℂ V)} (hf : S.Finite)
    {Q : Submodule ℂ V} (hq : Q ∈ S) {U : Set (Submodule ℂ V)} (hu : U ∈ 𝓝 Q) :
    ∃ A ⊆ U, IsOpen A ∧ Q ∈ A ∧
      ∀ᶠ g : C.realGroup in 𝓝 1,
        ∃! R, R ∈ (fun P ↦ P.map g.val.toLinearMap) '' S ∧ R ∈ A := by
  obtain ⟨D,hD,hdisj⟩ := separate hf
  let A := interior (U ∩ D Q)
  have ha : Q ∈ A := mem_interior_iff_mem_nhds.mpr (inter_mem hu (hD Q))
  refine ⟨A,interior_subset.trans Set.inter_subset_left,isOpen_interior,ha,?_⟩
  have hn : ∀ᶠ g : C.realGroup in 𝓝 1, ∀ P ∈ S, P.map g.val.toLinearMap ∈ D P :=
    hf.eventually_all.mpr fun P _ ↦ flag_near C P (hD P)
  filter_upwards [hn,flag_near C Q (isOpen_interior.mem_nhds ha)] with g h hg
  refine ⟨Q.map g.val.toLinearMap,⟨⟨Q,hq,rfl⟩,hg⟩,?_⟩
  rintro _ ⟨⟨P,hp,rfl⟩,hP⟩
  have e : P = Q := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hp hq hne) (h P hp) (interior_subset hP).2
  rw [e]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
