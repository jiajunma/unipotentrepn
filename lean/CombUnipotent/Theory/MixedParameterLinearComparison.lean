import CombUnipotent.Theory.MixedParameterLinearPacket

/-! # Uniqueness of the full section model with prescribed coordinates -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open InducedUnitary MeasureTheory Topology

namespace AtLevi
variable {G H : Type} [_root_.Group G] [_root_.Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {A : Decomposition Q dk} {l : Q →* H} {X : Action H} {Y Y' : Action G}
  {m : AtLevi A l X Y} {n : AtLevi A l X Y'}

theorem compare (hm : m.Full) (hn : n.Full) :
    ∃ e : Action.Match Y Y', ∀ y g, n.realize (e.f y) g = m.realize y g := by
  obtain ⟨T,h⟩ := SmoothInduction.Full.lift hn hm.complete
    (SmoothInduction.value m.sections) hm.smooth (fun v a g ↦ m.covariance a g v)
  have ht : ∀ y g, n.realize (T y) g = m.realize y g := h
  have hi : Y.Intertwines Y' T := by
    intro g y
    apply n.faithful
    apply ContinuousMap.ext
    intro a
    rw [ht,m.translate,n.translate,ht]
  have hf : Function.Injective T := by
    intro y z e
    apply m.faithful
    apply ContinuousMap.ext
    intro g
    rw [← ht,e,ht]
  have ho : Function.Surjective T := by
    intro z
    obtain ⟨y,hy⟩ := hm.onto _ (hn.smooth z) (fun a g ↦ n.covariance a g z)
    exact ⟨y,n.faithful (ContinuousMap.ext fun g ↦ (ht y g).trans (hy g))⟩
  have he := IsOpenEmbedding.of_continuous_injective_isOpenMap T.continuous hf
    (hm.complete.openMap hn.complete T ho)
  exact ⟨⟨T,hi,he.toIsEmbedding,ho⟩,ht⟩

end AtLevi

namespace Segment
open TypeAPacket
variable {L : A.Linear} {F : Linear.Family L}

namespace Series
variable (S : Series F) (p : Linear.Paint L) {X : Action (Linear.Group L)}
  (n : Scalar S.integration p X)

theorem compare (h : n.normalized.Full) :
    ∃ e : Action.Match (S.action p) X, ∀ y g, n.realize (e.f y) g = (S.sections p).realize y g :=
  AtLevi.compare (S.full p) h

end Series
end Segment

end BMSZ.Theory.MixedParameter
