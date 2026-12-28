import CombUnipotent.Theory.GoodIntegralGeneratedCompact
import CombUnipotent.Theory.GoodIntegralGeneratedNoncompact

/-! # The Cartan decomposition bounds every real infinitesimal operator -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Generation
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module MeasureTheory QuotientDual
open scoped Classical
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open Analysis.Positive.ClassicalRoots.Native.Extension
open Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} (a : S.CoverData) {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable [T2Space E]

theorem tangent_operator (Y : tangentSpace S)
    {R : Submodule ℂ E} (h : Preserves S.native.K.subtype π R)
    (f : FiniteDimensional ℂ R) {x : E} (hx : x ∈ R) :
    WeakAction.operator a w Y x ∈ rise (derivative a w).act R := by
  obtain ⟨X,hX,hY⟩ := Y.prop
  have ht := theta_real hX
  let b : real S.space := ⟨X + S.space.theta X,(real S.space).add_mem hX ht⟩
  let c : noncompact S.space := ⟨X - S.space.theta X,(real S.space).sub_mem hX ht,
    by rw [map_sub,S.space.theta_sq,neg_sub]⟩
  have hb : S.space.theta b.val = b.val := by
    simp only [b,map_add,S.space.theta_sq,add_comm]
  have he : toTangent S b + part S c = Y + Y := by
    apply Subtype.ext
    change (matrices S.space) (X + S.space.theta X) + matrices S.space (X - S.space.theta X) =
      Y.val + Y.val
    change matrices S.space X = Y.val at hY
    rw [map_add,map_sub,hY]
    abel
  let M := rise (derivative a w).act R
  let d := WeakAction.differential a w
  have hm : d (toTangent S b) x + d (part S c) x ∈ M :=
    M.add_mem (Submodule.mem_sup_left (compact_operator a w b hb h f hx))
      (noncompact_operator a w c hx)
  change (d (toTangent S b) + d (part S c)) x ∈ M at hm
  rw [← map_add,he,map_add] at hm
  change d Y x + d Y x ∈ M at hm
  rw [← two_smul ℂ] at hm
  exact (M.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp hm

end BMSZ.Theory.GoodIntegral.Generation
