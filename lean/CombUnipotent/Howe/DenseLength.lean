import CombUnipotent.Analysis.NativeTheta
import CombUnipotent.Howe.ClosedImages
import CombUnipotent.Howe.Native
import CombUnipotent.Analysis.ThetaFiltration

/-!
# Finite length and strictness for a dense image

A dense map from a smooth representation of finite length to a smooth
moderate representation hits every compact-finite vector. Use the two
chain conditions on the inverse images in the compact-finite space.
This allows the closed image theorem to be applied to the new target.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe BMSZ.Howe.Scale QuotientDual StarExact.Decay BMSZ.Analysis.SectionTen.Moment OpenCell.Frechet

attribute [local instance] dk_compact dk_count dk_open dk_finite dk_inv dk_right

variable {S : ClassicalGroup} {d : S.CoverData}
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : S.G →* (E →L[ℂ] E)} {σ : S.G →* (F →L[ℂ] F)}
  (a : CasselmanWallach d π) (b : SmoothModerate S σ) (T : E →L[ℂ] F)
  (he : ∀ g x, T (π g x) = σ g (T x)) (hd : DenseRange T)

include a b he hd

theorem finite_of_dense {y : F} (hy : FiniteOrbit S.native.K.subtype σ y) :
    ∃ x, FiniteOrbit S.native.K.subtype π x ∧ T x = y := by
  have := a.poly
  have := b.poly
  have := a.separated
  have := b.separated
  have := a.count
  have := b.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := b.complete
  have := separating (X := E)
  obtain ⟨κ,hc,hf,h⟩ := StarExact.reproduced_inverse
    (finite_reproduced S.dk S.native.K.subtype σ y ((b.strong y).comp continuous_subtypeVal) hy)
  obtain ⟨A,hA,ha⟩ := compact_average_finite S.dk hc hf a.admits.strong a.admissible
  obtain ⟨B,hB⟩ := compact_average S.dk (T := fun k ↦ σ (S.native.K.subtype k)⁻¹)
    hc b.admits.strong
  have hT (x) : T (A x) = B (T x) := by
    apply Represents.unique _ (hB _)
    simpa only [Function.comp_def,map_smul,he] using (ha x).map T
  have hy' : B y = y := (hB y).unique fun L ↦ ⟨(hB y L).1,by
    simpa only [map_smul,smul_eq_mul] using h L⟩
  let V := (LinearMap.range A.toLinearMap).map T.toLinearMap
  have hm : B y ∈ V := by
    apply closure_minimal _ (V.isClosed_of_finiteDimensional.preimage B.continuous) (hd y)
    rintro _ ⟨x,rfl⟩
    exact ⟨_,LinearMap.mem_range_self _ x,hT x⟩
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := hm
  obtain ⟨v,hv,hv'⟩ := orbit_of_average a.admits.strong a.admits.average hc hf x
  have heq : A x = v := (ha x).unique fun L ↦ ⟨(ha x L).1,by
    simpa only [map_smul,smul_eq_mul] using hv' L⟩
  exact ⟨v,hv,(congrArg T heq.symm).trans (hx.trans hy')⟩

theorem dense_length : CasselmanWallach d σ := by
  have := b.poly
  have := b.separated
  have := separating (X := F)
  obtain ⟨D,hD⟩ := a.length
  obtain ⟨B⟩ := smooth_differential b d
  let i := S.native.K.subtype
  let f (N : HarishChandra.Parts (π := σ) i B) : HarishChandra.Parts (π := π) i D :=
    ⟨finiteSpace i π ⊓ N.val.comap T.toLinearMap,inf_le_left, by
      intro k x hx
      refine ⟨hD.stable.2.1 k _ hx.1,?_⟩
      change T (π (i k) x) ∈ N.val
      rw [he]
      exact N.prop.2.1 k _ hx.2, by
      intro j x hx
      refine ⟨hD.stable.2.2 j _ hx.1,?_⟩
      change T (D.atLine j x) ∈ N.val
      rw [D.intertwines T he B]
      exact N.prop.2.2 j _ hx.2⟩
  have hm : StrictMono f := by
    intro M N h
    refine lt_iff_le_not_ge.mpr ⟨inf_le_inf_left _ (Submodule.comap_mono h.le),fun hs ↦ h.not_ge ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := finite_of_dense a b T he hd (N.prop.1 hy)
    exact (show x ∈ (f M).val from hs (show x ∈ (f N).val from ⟨hx,hy⟩)).2
  refine ⟨b,B,⟨le_rfl,?_,?_⟩,(InvImage.wf f hD.acc).mono (fun _ _ h ↦ hm h),
    (InvImage.wf f hD.dcc).mono (fun _ _ h ↦ hm h)⟩
  · intro k y hy
    obtain ⟨x,hx,rfl⟩ := finite_of_dense a b T he hd hy
    rw [← he]
    exact FiniteOrbit.map T he (hD.stable.2.1 k x hx)
  intro j y hy
  obtain ⟨x,hx,rfl⟩ := finite_of_dense a b T he hd hy
  rw [← D.intertwines T he B]
  exact FiniteOrbit.map T he (hD.stable.2.2 j x hx)

theorem dense_surjective : Function.Surjective T := by
  have hc := closed_image d a.toSmoothModerate (dense_length a b T he hd) T he
  exact fun y ↦ show y ∈ Set.range T from hc.closure_eq ▸ hd y

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
