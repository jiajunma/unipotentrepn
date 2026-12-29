import CombUnipotent.Howe.DenseFactor

/-!
# A closed invariant relation with dense first projection

The first factor only needs smooth moderate growth. Divide it by
the closed horizontal part of the relation. The projection onto
this quotient factors through the finite length second factor.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe BMSZ.Howe.Scale StarExact QuotientDual
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable {S : ClassicalGroup} {d : S.CoverData}
  {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {π : S.G →* (E →L[ℂ] E)} {τ : S.G →* (X →L[ℂ] X)}
  (a : SmoothModerate S π) (c : CasselmanWallach d τ)
  (L : Submodule ℂ (E × X)) (hc : IsClosed (L : Set (E × X)))
  (hs : ∀ g y x, (y,x) ∈ L → (π g y,τ g x) ∈ L)
  (hd : DenseRange (fun z : L ↦ z.val.1))

include a c hc hs hd

theorem dense_projection : ∀ y, ∃ x, (y,x) ∈ L := by
  have := a.poly
  have := a.separated
  have := a.count
  have := c.poly
  have := c.count
  have := c.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := c.complete
  let K := L.comap (LinearMap.inl ℂ E X)
  have : IsClosed (K : Set E) := hc.preimage (continuous_id.prodMk continuous_const)
  have := first_quotient K
  have hk (g) (y) (hy : y ∈ K) : π g y ∈ K := by
    have h := hs g y 0 hy
    rw [map_zero] at h
    exact h
  let σ := Globalization.quotient π K hk
  have b : SmoothModerate S σ := a.descend K.mkQL K.isOpenMap_mkQ K.mkQ_surjective
    (fun _ _ ↦ rfl) (QuotientAddGroup.completeSpace_right _ K.toAddSubgroup)
  have st (g) (z : E × X) (hz : z ∈ L) : paired π τ g z ∈ L := hs g z.1 z.2 hz
  have e := restricted_smooth (paired_smooth a c.toSmoothModerate) L hc st
  let p := (ContinuousLinearMap.snd ℂ E X).comp L.subtypeL
  let q := K.mkQL.comp ((ContinuousLinearMap.fst ℂ E X).comp L.subtypeL)
  have hker : p.ker ≤ q.ker := by
    rintro ⟨⟨y,x⟩,h⟩ hx
    obtain rfl : x = 0 := hx
    exact (Submodule.Quotient.mk_eq_zero K).mpr h
  have hq : DenseRange q := by
    intro v
    obtain ⟨y,rfl⟩ := K.mkQ_surjective v
    refine closure_minimal ?_ (isClosed_closure.preimage K.mkQL.continuous) (hd y)
    rintro _ ⟨z,rfl⟩
    exact subset_closure (Set.mem_range_self (f := q) z)
  intro y
  obtain ⟨⟨⟨u,x⟩,hux⟩,he⟩ := dense_factor e b c p (fun _ _ ↦ rfl) q (fun _ _ ↦ rfl) hker hq
    (K.mkQ y)
  have h : y-u ∈ K := (Submodule.Quotient.mk_eq_zero K).mp (by
    change K.mkQ (y-u) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he.symm)
  have ht := L.add_mem (show (y-u,0) ∈ L from h) hux
  exact ⟨x,by simpa using ht⟩

theorem dense_graph (hv : ∀ x, ((0:E),x) ∈ L → x = 0) :
    ∃ T : E →L[ℂ] X, ∀ y, (y,T y) ∈ L := by
  have := a.poly
  have := a.separated
  have := a.count
  have := c.poly
  have := c.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := c.complete
  let p := (ContinuousLinearMap.fst ℂ E X).comp L.subtypeL
  have hi : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨⟨y,x⟩,h⟩ he
    obtain rfl : y = 0 := he
    exact Subtype.ext (Prod.ext rfl (hv x h))
  have ho : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := dense_projection a c L hc hs hd y
    exact ⟨⟨(y,x),hx⟩,rfl⟩
  let i := LinearEquiv.ofBijective p.toLinearMap ⟨hi,ho⟩
  have hi' : Continuous i.symm :=
    ((show IsOpenMap p from projection_open hc ho).isQuotientMap p.continuous ho).continuous_iff.mpr
      (continuous_id.congr (fun z ↦ (i.symm_apply_apply z).symm))
  refine ⟨⟨(LinearMap.snd ℂ E X).comp (L.subtype.comp i.symm.toLinearMap),
    continuous_snd.comp (continuous_subtypeVal.comp hi')⟩,?_⟩
  intro y
  have he : (i.symm y).val.1 = y := i.apply_symm_apply y
  change (y,(i.symm y).val.2) ∈ L
  exact Eq.mp (congrArg (fun z ↦ (z,(i.symm y).val.2) ∈ L) he) (i.symm y).prop

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
