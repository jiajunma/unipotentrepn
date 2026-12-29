import CombUnipotent.Analysis.OpenCellCompactOneParamType
import CombUnipotent.Analysis.NativeRallisSourceTopology

/-! # Full differentiation includes the compact words -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open OpenCell.Closure
variable {G K E : Type} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  {S : G → E →L[ℂ] E} {i : K →* G} {p : Seminorm ℂ E}

theorem full_word (hi : Continuous i) {T : E →L[ℂ] E}
    (h : Word (S ∘ i) {d | Direction d} T) :
    Word S {d | Direction d} T := by
  induction h with
  | identity => exact .identity
  | @derivative d T hp hd => exact .derivative (p := i ∘ d) (Direction.map _ hi hp) hd
  | comp _ _ ha hb => exact .comp ha hb

theorem full_topology (hi : Continuous i)
    (h : SmoothTopology (S ∘ i) {d | Direction d} p) :
    SmoothTopology S {d | Direction d} p := by
  constructor
  intro q hq
  obtain ⟨n,T,c,hc,ht,hb⟩ := h.out q hq
  exact ⟨n,T,c,hc,fun j ↦ full_word hi (ht j),hb⟩

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
