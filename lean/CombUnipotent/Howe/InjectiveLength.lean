import CombUnipotent.Howe.FixedBound
import CombUnipotent.Analysis.QuotientDualDescent

/-!
# Finite length along an injective intertwiner

The inverse need not be continuous. The finite compact orbit condition
is algebraic, and closedness of the image plays no role in either chain
condition on the Harish-Chandra module.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.QuotientDual Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.StarExact.Decay
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]

theorem finite_preimage {K G : Type} [Group K] [Group G]
    {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)}
    (T : E →L[ℂ] F) (hi : Function.Injective T) (he : ∀ g x, T (π g x) = σ g (T x))
    {i : K →* G} {x : E} (hx : FiniteOrbit i σ (T x)) : FiniteOrbit i π x := by
  let N := Submodule.span ℂ (Set.range fun k ↦ π (i k) x)
  let M := Submodule.span ℂ (Set.range fun k ↦ σ (i k) (T x))
  have : FiniteDimensional ℂ M := hx
  have hm : N ≤ M.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change T (π (i k) x) ∈ M
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self k)
  let f := (T.toLinearMap.comp N.subtype).codRestrict M (fun v ↦ hm v.prop)
  exact FiniteDimensional.of_injective f (fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h)))

variable {A : ClassicalGroup} {δ : A.CoverData} {π : A.G →* (E →L[ℂ] E)}
  {σ : A.G →* (F →L[ℂ] F)}

theorem smooth_differential (a : SmoothModerate A π) (δ : A.CoverData) :
    Nonempty (Differential (A.native.paths δ.finite) π) := by
  have := a.poly
  have := a.separated
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have hp (j) : Direction ((A.native.paths δ.finite).line j) :=
    let h := (A.native.axes δ.finite).axis j
    ⟨h.cont, h.zero, h.add⟩
  choose D hD using fun j ↦ generator (π := π) (hp j)
    (fun x L ↦ (a.smooth _ (hp j) x L).of_le (by simp))
  refine ⟨⟨fun j ↦ (D j).toLinearMap, fun j x L ↦ ?_⟩⟩
  have e := hD j x L 0
  rw [(hp j).zero, map_one, one_apply_eq_self] at e
  exact e

theorem injective_length (a : SmoothModerate A π) (b : CasselmanWallach δ σ)
    (T : E →L[ℂ] F) (hi : Function.Injective T) (he : ∀ g x, T (π g x) = σ g (T x)) :
    CasselmanWallach δ π := by
  have := b.poly
  have := b.separated
  have := separating (X := F)
  obtain ⟨B, hb⟩ := b.length
  obtain ⟨D⟩ := smooth_differential a δ
  let i := A.native.K.subtype
  let f (N : HarishChandra.Parts (π := π) i D) : HarishChandra.Parts (π := σ) i B :=
    ⟨N.val.map T.toLinearMap, by
      rintro _ ⟨x, hx, rfl⟩
      exact FiniteOrbit.map T he (N.prop.1 hx), by
      rintro k _ ⟨x, hx, rfl⟩
      exact ⟨_, N.prop.2.1 k _ hx, he _ _⟩, by
      rintro j _ ⟨x, hx, rfl⟩
      exact ⟨_, N.prop.2.2 j _ hx, D.intertwines T he B j x⟩⟩
  have hm : StrictMono f := by
    intro M N hmn
    refine lt_iff_le_not_ge.mpr ⟨Submodule.map_mono hmn.le, fun h ↦ hmn.not_ge ?_⟩
    intro x hx
    obtain ⟨y, hy, hyx⟩ := h (show T x ∈ (f N).val from ⟨x, hx, rfl⟩)
    exact (hi hyx) ▸ hy
  refine ⟨a, D, ⟨le_rfl, ?_, ?_⟩, (InvImage.wf f hb.acc).mono (fun _ _ h ↦ hm h),
    (InvImage.wf f hb.dcc).mono (fun _ _ h ↦ hm h)⟩
  · intro k x hx
    apply finite_preimage T hi he
    rw [he]
    exact hb.stable.2.1 k _ (FiniteOrbit.map T he hx)
  intro j x hx
  apply finite_preimage T hi he
  rw [D.intertwines T he B]
  exact hb.stable.2.2 j _ (FiniteOrbit.map T he hx)

end BMSZ.Howe.Scale
