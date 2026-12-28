import CombUnipotent.Theory.GoodIntegralPathContinuity

/-! # The principal action is regular if its scalar compact values are jointly smooth -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

variable {C : CompactCoordinates R.native.K} (S : ScalarSection u ψ L)

def JointAction (C : CompactCoordinates R.native.K) (S : ScalarSection u ψ L) : Prop :=
  ∀ d : ℝ → R.G, Direction d → ∀ x, Joint C (fun k t ↦ S.compact (L.τ (d t) x) k)

theorem JointAction.compact (h : JointAction C S) : CompactTest S where
  pointwise d hd x := (h d hd x).at_time_zero S.inj S.full
  lines d hd x := by
    have he : ContinuousAt (fun s ↦ L.τ (d s) x) 0 := (h d hd x).at_zero S.inj S.full
    rw [continuous_iff_continuousAt]
    intro t
    have a := (L.τ (d t)).continuous.continuousAt.comp (he.comp_of_eq
      (continuous_id.sub (continuous_const (y := t))).continuousAt (sub_self t))
    apply a.congr_of_eventuallyEq
    filter_upwards with s
    change L.τ (d s) x = L.τ (d t) (L.τ (d (s-t)) x)
    change L.τ (d s) x = (L.τ (d t) * L.τ (d (s-t))) x
    rw [← map_mul,← hd.add,add_sub_cancel]

end Directional

end BMSZ.Theory.GoodIntegral
