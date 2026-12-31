import CombUnipotent.Theory.DistributionPositive
import CombUnipotent.Theory.PacketCharts

/-! # Read the actual simple label from a virtual block expansion -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace CharacterSpace.Block

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {G I : Type} [Group G]
    {X : CharacterSpace G} (B : X.Block I) (hx : X ∈ D.characters G)
    (hc : X.ClosedUnderSubobjects)

include hx hc in
theorem trace_index {U : Action G} (hu : U ∈ X.cw) (su : U.Simple)
    (h : X.trace U ∈ LinearMap.range B.expand) :
    ∃! i : I, Nonempty (Action.Match U (B.π i)) := by
  obtain ⟨w, hw⟩ := h
  have h₀ := B.outside_expand hx hc w
  rw [hw,B.outside_simple hx hc hu su] at h₀
  split at h₀
  · next p =>
      obtain ⟨i,hi⟩ := p
      obtain ⟨m⟩ := simple_match hx hu (B.member i) su (B.simple i) hi.symm
      refine ⟨i,⟨m⟩,?_⟩
      rintro j ⟨n⟩
      let d := n.symm.trans m
      exact B.separate j i (GoodTower.equivalence d) d.intertwines
  · exact (one_ne_zero h₀).elim

end CharacterSpace.Block

end BMSZ.Theory
