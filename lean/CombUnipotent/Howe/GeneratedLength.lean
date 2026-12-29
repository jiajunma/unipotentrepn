import CombUnipotent.Howe.GeneratedStep

/-! # A series within the generated category by descent on embedded ranges -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Object
open BMSZ BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
open BMSZ.Howe.SmoothTower

/-- Use both chain conditions on the original action to construct a series in this category. -/
theorem length_of_chains {R : ClassicalGroup} {X : Theory.Action R.G} (a : Object R X)
    (asc : ACC (operators X))
    (desc : WellFounded ((· < ·) : Invariant (operators X) → _ → Prop)) :
  GoodCoinvariant.Length (category R) X := by
  let L (N : Invariant (operators X)) :=
    ∀ (Y : Theory.Action R.G), Object R Y →
      ∀ f : Y.V →L[ℂ] X.V, Y.Intertwines X f →
        Topology.IsClosedEmbedding f → f.toLinearMap.range = N.val →
          GoodCoinvariant.Length (category R) Y
  have h : ∀ N, L N := by
    intro N
    refine desc.induction N ?_
    intro M ih Y b f e k r
    rcases subsingleton_or_nontrivial Y.V with h | h
    · exact .zero h
    · obtain ⟨U, Z, u, z, ⟨t⟩, hs⟩ :=
        generated_step b (embedded_chains f e k asc desc).1
      have v : U.Intertwines X (f.comp t.i) :=
        fun g x ↦ (congrArg f (t.inc g x)).trans (e g (t.i x))
      let c : Topology.IsClosedEmbedding (f.comp t.i) := k.comp t.closed
      let K : Invariant (operators X) :=
        ⟨_, range_invariant _ v (k.comp t.closed)⟩
      have hK : K < M := by
        change K.val < M.val
        exact (strict_step f k.injective t hs).trans_eq r
      exact .step u b z t hs (ih K hK U u _ v c rfl)
  exact h (whole _) X a (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl)
    Topology.IsClosedEmbedding.id (LinearMap.range_id)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Object
