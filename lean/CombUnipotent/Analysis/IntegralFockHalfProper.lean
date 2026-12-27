import CombUnipotent.Analysis.IntegralFockHalfFibre

/-! # The compact commutator presentation is a proper quotient map -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two ClassicalSpace
  SectionTen.Moment.Fock.Schrodinger

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup G] [T2Space G]
open Canonical.Action
open scoped Matrix

variable [IsTopologicalGroup K]

omit [IsTopologicalGroup G] [T2Space G] [IsTopologicalGroup K] in
include X in
theorem gram_bound (s : Set K) (hs : IsCompact s) :
    ∃ U : Set K, IsCompact U ∧ ∀ g : K, ∀ h ∈ s,
      C.polarGram (M.rep g) = M.rep h → g ∈ U := by
  have hc : Continuous fun h ↦ (Matrix.trace (M.matrix h)).re := by
    have hm := X.native.continuous
    fun_prop
  obtain ⟨B,hB⟩ := (hs.image hc).bddAbove
  refine ⟨{g | ∀ i j, ‖M.matrix g i j‖ ≤ B+1},
    X.native.compact_of_bound ?_ (B+1) (fun _ hg ↦ hg),?_⟩
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    exact ((continuous_apply j).comp ((continuous_apply i).comp X.native.continuous)).norm
  intro g h hh he i j
  have hd := M.entry_bound a X.matched.fits g i j
  rw [← M.trace_moments,pow_one,← M.gram_matrix,he] at hd
  have hu : ‖M.matrix g i j‖^2 ≤ B := hd.trans (hB (Set.mem_image_of_mem _ hh))
  nlinarith [sq_nonneg (‖M.matrix g i j‖ - 1)]

theorem word_proper [LocallyCompactSpace G] :
    IsProperMap (word X.inverterLift) := by
  have : CompactSpace (Kernel.compact X.defining.data.rep) := X.compact
  have hc : Continuous (word X.inverterLift) := by unfold word; fun_prop
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,fun s hs ↦ ?_⟩
  let r := fun p : Kernel.compact X.defining.data.rep × G ↦
    (X.cover.proj p.1)⁻¹ * ((M.L:K)⁻¹ * X.cover.proj p.2 * (M.L:K))
  have hr : Continuous r := by
    have := X.cover.cont
    unfold r
    fun_prop
  obtain ⟨U,hU,hu⟩ := X.gram_bound _ ((isCompact_univ.prod hs).image hr)
  apply (isCompact_univ.prod ((X.cover.proper.isCompact_preimage hU).inv)).of_isClosed_subset
    (hs.isClosed.preimage hc)
  intro p hp
  refine ⟨Set.mem_univ _,?_⟩
  change X.cover.proj (p.2⁻¹) ∈ U
  refine hu _ (r (p.1,word X.inverterLift p))
    (Set.mem_image_of_mem _ (show (p.1,word X.inverterLift p) ∈ Set.univ ×ˢ s from
      ⟨Set.mem_univ _,hp⟩)) ?_
  have e := word_gram (j := X.inverterLift) (X.defining_surj C.inverter).choose_spec p
  unfold r
  simp only [map_mul,map_inv,M.rep_L]
  exact (inv_mul_eq_iff_eq_mul.mpr e).symm

theorem word_quotient [LocallyCompactSpace G] :
    Topology.IsQuotientMap (word X.inverterLift) :=
  X.word_proper.isClosedMap.isQuotientMap X.word_proper.continuous
    (word_surjective _ X.defining_surj _ (X.defining_surj C.inverter).choose_spec)

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
