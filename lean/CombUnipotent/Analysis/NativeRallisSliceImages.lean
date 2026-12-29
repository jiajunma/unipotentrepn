import CombUnipotent.Analysis.NativeRallisSlices

/-! # Finite sums and images of modules of finite length -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open MeasureTheory QuotientDual StarExact.Decay _root_.BMSZ.Analysis.SectionTen.Moment
open InductionStep InductionStep.ClassicalGroup Symplectic.RadialGrowth
open StarExact.IntegralTests BMSZ.Howe.Scale
open scoped Classical ContDiff

namespace HarishChandra
variable {V G K I E : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {P : Paths V G I} {π : G →* (E →L[ℂ] E)}
  {i : K →* G} {D : Differential P π} {U W : Submodule ℂ E}

theorem LengthOn.finite_sum {J : Type} (s : Finset J) (M : J → Submodule ℂ E)
    (h : ∀ j, LengthOn i D (M j)) : LengthOn i D (⨆ j ∈ s, M j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    refine ⟨⟨bot_le, ?_, ?_⟩, ?_, ?_⟩
    · intro k x hx
      simp [show x = 0 from hx]
    · intro j x hx
      simp [show x = 0 from hx]
    · refine ⟨fun M ↦ Acc.intro M fun N hlt ↦ False.elim (hlt.not_ge ?_)⟩
      exact N.prop.1.trans bot_le
    refine ⟨fun M ↦ Acc.intro M fun N hlt ↦ False.elim (hlt.not_ge ?_)⟩
    exact M.prop.1.trans bot_le
  | @insert j s hj ih =>
    rw [Finset.iSup_insert]
    exact (h j).sup ih

theorem LengthOn.full (h : LengthOn i D (finiteSpace i π)) : FiniteLength i D := by
  let u (M : Parts i D) : Slices i D (finiteSpace i π) := ⟨M.val,M.prop.1,M.prop⟩
  have hm : StrictMono u := fun _ _ h ↦ h
  exact ⟨h.stable, (InvImage.wf u h.acc).mono (fun _ _ h ↦ hm h),
    (InvImage.wf u h.dcc).mono (fun _ _ h ↦ hm h)⟩

variable {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [PolynormableSpace ℂ F] [T2Space F]
  {σ : G →* (F →L[ℂ] F)}

theorem FiniteLength.image (a : FiniteLength i D) (T : E →L[ℂ] F)
    (hi : Function.Injective T) (he : ∀ g x, T (π g x) = σ g (T x))
    (B : Differential P σ) :
    LengthOn i B ((finiteSpace i π).map T.toLinearMap) := by
  have := separating (X := F)
  let f (N : Slices i B ((finiteSpace i π).map T.toLinearMap)) : Parts i D :=
    ⟨N.val.comap T.toLinearMap, fun _ hx ↦ finite_preimage T hi he (N.prop.2.1 hx), by
      intro k x hx
      change T (π (i k) x) ∈ N.val
      rw [he]
      exact N.prop.2.2.1 k _ hx, by
      intro j x hx
      change T (D.atLine j x) ∈ N.val
      rw [D.intertwines T he B]
      exact N.prop.2.2.2 j _ hx⟩
  have hm : StrictMono f := by
    intro M N hmn
    refine lt_iff_le_not_ge.mpr ⟨Submodule.comap_mono hmn.le,fun h ↦ hmn.not_ge ?_⟩
    intro x hx
    obtain ⟨y,_,rfl⟩ := N.prop.1 hx
    exact h (show y ∈ (f N).val from hx)
  refine ⟨⟨?_, ?_, ?_⟩, (InvImage.wf f a.acc).mono (fun _ _ h ↦ hm h),
    (InvImage.wf f a.dcc).mono (fun _ _ h ↦ hm h)⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact FiniteOrbit.map T he hx
  · rintro k _ ⟨x,hx,rfl⟩
    exact ⟨_, a.stable.2.1 k _ hx, he _ _⟩
  rintro j _ ⟨x,hx,rfl⟩
  exact ⟨_, a.stable.2.2 j _ hx, D.intertwines T he B j x⟩

end HarishChandra
end BMSZ.Analysis.SectionTen
