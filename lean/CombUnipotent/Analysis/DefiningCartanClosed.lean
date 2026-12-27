import CombUnipotent.Analysis.DefiningCartanMatrix

/-! # Closed matrix image of the full real group -/

noncomputable section
namespace BMSZ.ClassicalSpace.MatrixModel
open Topology

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

/-- The defining equations already imply invertibility.
There is no separate determinant locus to remove. -/
theorem endomorphism_mem {F : Module.End ℂ V}
    (hB : ∀ x y, C.B (F x) (F y) = C.B x y) (hJ : ∀ x, C.J (F x) = F (C.J x)) :
    ∃ g : G, (M.rep g).val.toLinearMap = F := by
  have hi : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr fun x hx ↦ C.nondegenerate.1 x fun y ↦ ?_
    rw [← hB,hx,map_zero,LinearMap.zero_apply]
  let e := LinearEquiv.ofBijective F ⟨hi,LinearMap.surjective_of_injective hi⟩
  let a : C.realGroup := ⟨e,hB,hJ⟩
  exact ⟨M.rep.symm a,by rw [M.rep.apply_symm_apply]; rfl⟩

theorem closed_range : IsClosed (Set.range M.matrix) := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  let b := C.polarBasis
  let L := Matrix.toLin b b
  have he : Set.range M.matrix =
      (⋂ x, ⋂ y, {A | C.B (L A x) (L A y) = C.B x y}) ∩
        ⋂ x, {A | C.J (L A x) = L A (C.J x)} := by
    ext A
    simp only [Set.mem_range,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g,rfl⟩
      have hl : L (M.matrix g) = (M.rep g).val.toLinearMap :=
        Matrix.toLin_toMatrix b b _
      rw [hl]
      exact (M.rep g).property
    · rintro ⟨hB,hJ⟩
      obtain ⟨g,hg⟩ := M.endomorphism_mem hB hJ
      refine ⟨g,?_⟩
      rw [matrix,hg]
      exact LinearMap.toMatrix_toLin b b A
  rw [he]
  have hc (x : V) : Continuous fun A ↦ L A x :=
    (L.toLinearMap.flip x).continuous_of_finiteDimensional
  apply IsClosed.inter
  · refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq ?_ continuous_const
    have hb (A) : C.B (L A x) (L A y) = ∑ i, b.coord i (L A y) * C.B (L A x) (b i) := by
      conv_lhs => rw [← b.sum_repr (L A y)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,smul_eq_mul,Module.Basis.coord_apply]
    simp_rw [hb]
    exact continuous_finsetSum _ fun i _ ↦
      ((b.coord i).continuous_of_finiteDimensional.comp (hc y)).mul
        ((C.B.flip (b i)).continuous_of_finiteDimensional.comp (hc x))
  · refine isClosed_iInter fun x ↦ isClosed_eq ?_ (hc (C.J x))
    have hj (A) : C.J (L A x) = ∑ i, star (b.coord i (L A x)) • C.J (b i) := by
      conv_lhs => rw [← b.sum_repr (L A x)]
      simp only [map_sum, map_smulₛₗ, starRingEnd_apply, Module.Basis.coord_apply]
    simp_rw [hj]
    exact continuous_finsetSum _ fun i _ ↦
      ((b.coord i).continuous_of_finiteDimensional.comp (hc x)).star.smul continuous_const

variable {M}

theorem Native.embedding (h : M.Native) : IsClosedEmbedding M.matrix :=
  ⟨⟨h,M.matrix_injective⟩,M.closed_range⟩

theorem Native.compact_of_bound (h : M.Native) {K : Set G} (hK : IsClosed K) (B : ℝ)
    (hb : ∀ g ∈ K, ∀ i j, ‖M.matrix g i j‖ ≤ B) : IsCompact K := by
  let I := Fin (Module.finrank ℂ V)
  let S := Set.pi (Set.univ : Set I) fun _ ↦
    Set.pi (Set.univ : Set I) fun _ ↦ Metric.closedBall (0 : ℂ) B
  have hs : IsCompact S := isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  apply (h.embedding.isCompact_preimage hs).of_isClosed_subset hK
  intro g hg i _ j _
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hb g hg i j)

end BMSZ.ClassicalSpace.MatrixModel
