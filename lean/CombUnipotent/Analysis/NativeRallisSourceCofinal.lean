import CombUnipotent.Analysis.NativeRallisSourceDyadic

/-! # Cofinality of differential seminorms for a Casselman--Wallach source -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
variable {A : ClassicalGroup} {d : A.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : A.G →* (E →L[ℂ] E)} {P : BMSZ.Howe.Scale.Controlled π → Prop}

theorem cofinal (a : CasselmanWallach d π)
    (h : ∀ D, (∀ j, Generates π ((coordinates d).d j) (D j)) → Next D P)
    (p : BMSZ.Howe.Scale.Controlled π) (hp : P p) (hi : ∀ x, p.p x = 0 → x = 0)
    (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ r, P r ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, q x ≤ C * r.p x := by
  obtain ⟨t,ht⟩ := controlled a.toSmoothModerate q hq
  let c := coordinates d
  obtain ⟨D,hD⟩ := c.axes.generators a.toSmoothModerate
  let T := ContinuousLinearMap.id ℂ E
  have hx : FixedBounds T p t D :=
    fixed_bound c.axes a hD T Function.injective_id (fun _ _ ↦ rfl) p hi t
  have hy := polynomial_bound a a.toSmoothModerate T (fun _ _ ↦ rfl) p t hD hx
  obtain ⟨r,hr,C,hC,hb⟩ := (h D hD).recovers c a.strong hD p t hp hy
  exact ⟨r,hr,C,hC,fun x ↦ (ht x).trans (hb x)⟩

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
