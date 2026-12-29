import CombUnipotent.Analysis.NativeSmoothChains
import CombUnipotent.Analysis.StarGenerationTransfer
import CombUnipotent.Analysis.IntegralTenChain
import CombUnipotent.Analysis.PositivePeterNative

/-!
# Closed chains and the simple head for the smooth category

Use the same transfer of the two chain conditions as the Rallis
quotient. The native theorem applies to each nonzero finite length
object and also to its positive quotients.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory QuotientDual StarExact.Decay Moment

attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

variable {A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  {d : A.CoverData}

namespace CasselmanWallach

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
