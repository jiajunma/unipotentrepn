import CombUnipotent.Analysis.NativeRallisSourceRiesz

/-! # The smooth pair structure from the native contragredient category -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Directional Symplectic
variable {A : ClassicalGroup} {d : A.CoverData}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  [PolynormableSpace ℂ H] [T2Space H] [FirstCountableTopology H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

/-- A common inner product realization and both compact smooth topologies.
The inputs refer only to the given group, actions and pairing. -/
theorem smooth_pair (a : Contragredient d π σ B) (hπ : Genuine A.native.defining π) :
    Nonempty (SmoothPair A π σ B) := by
  have := BMSZ.Analysis.SectionTen.Moment.separating (X := E)
  have := BMSZ.Analysis.SectionTen.Moment.separating (X := H)
  obtain ⟨u⟩ := CartanAxes.exists_axes A.space A.sig
  have w := a.left.toSmoothModerate.weakAction
  obtain ⟨Q,n,i,c,j,hj,hd,hb,hT,p,hp,he⟩ := placement a u w
  obtain ⟨v,hv⟩ := riesz_pair hj hd hp he
  exact of_realization hv hd a hπ u w hj hb hT

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
