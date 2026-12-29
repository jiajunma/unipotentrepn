import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Analysis.StarGenerationTransfer
import CombUnipotent.Analysis.IntegralTenChain
import CombUnipotent.Analysis.PositivePeterNative

/-!
# Closed chains and the simple head for the smooth category

Intersection with the compact finite space detects strict inclusions of
closed invariant subspaces. The chain conditions are the ones already
imposed on the Harish-Chandra module.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory QuotientDual StarExact.Decay Moment

attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

variable {A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  {d : A.CoverData}

namespace CasselmanWallach

theorem chains (a : CasselmanWallach d π) :
    ACC π ∧ WellFounded ((· < ·) : Invariant π → _ → Prop) := by
  have := a.poly
  have := a.separated
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have hc (x) : Continuous fun k : A.native.K ↦ π (A.native.K.subtype k)⁻¹ x :=
    (a.strong x).comp continuous_subtypeVal.inv
  have ha := accepts_compact (dk := A.dk) (σ := π)
    (i := fun k : A.native.K ↦ (A.native.K.subtype k)⁻¹) hc
  obtain ⟨D, hD⟩ := a.length
  let f (M : Invariant π) : HarishChandra.Parts (π := π) A.native.K.subtype D :=
    ⟨finiteSpace A.native.K.subtype π ⊓ M.val, inf_le_left,
      fun k x hx ↦ ⟨hD.stable.2.1 k x hx.1, M.prop.2 _ x hx.2⟩,
      fun j x hx ↦ ⟨hD.stable.2.2 j x hx.1, D.stable M.prop.1 M.prop.2 j x hx.2⟩⟩
  have hf : StrictMono f := by
    intro M N hmn
    refine lt_iff_le_not_ge.mpr ⟨fun _ hx ↦ ⟨hx.1, hmn.le hx.2⟩, fun hle ↦ hmn.not_ge ?_⟩
    exact closed_span hc A.native.separates ha N M fun x hx hfin ↦
      (show x ∈ (f M).val from hle (show x ∈ (f N).val from ⟨hfin, hx⟩)).2
  exact ⟨(InvImage.wf f hD.acc).mono fun _ _ h ↦ hf h,
    (InvImage.wf f hD.dcc).mono fun _ _ h ↦ hf h⟩

theorem simple_head [Nontrivial E] (a : CasselmanWallach d π) (h : Howe π) :
    ∃! M : Invariant π, MaximalIn (whole π) M := by
  have := a.separated
  let Z : Invariant π := ⟨⊥, isClosed_singleton, fun _ x hx ↦ by
    rw [Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _⟩
  obtain ⟨M, _, hm⟩ := maximal_in a.chains.1 (S := Z) (proper_iff.mpr bot_ne_top)
  exact ⟨M, hm, fun N hn ↦ h N M hn hm⟩

/-- In the presence of a positive invariant form, no proper nonzero
closed submodule survives uniqueness of the maximal kernel. -/
theorem positive_simple (a : CasselmanWallach d π) (h : Howe π) {B : Positive.Form E}
    (b : Positive.UnitaryForm (fun g ↦ π g) B) :
    Positive.Irreducible (fun g ↦ (π g).toLinearMap) := by
  have := a.poly
  have := a.separated
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  exact InductionStep.irreducible b a.chains.1 h a.admissible
    (accepts_compact (fun x ↦ (a.strong x).comp continuous_subtypeVal))
    (fun x ↦ (a.strong x).comp continuous_subtypeVal.inv) A.native.separates

end CasselmanWallach
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
