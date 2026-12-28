import CombUnipotent.Theory.GoodIntegralGroupProduct

/-! # Smoothness of the full scalar values in a matrix chart -/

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

open ContDiff

variable (S : ScalarSection u ψ L)
  (C : CompactCoordinates R.native.K)
  (m : Multiplication u.frame.native.large R.native.K.subtype)

theorem atGroup_product (p : u.frame.native.large) (j b : R.native.K) (w : L.X) :
    atGroup S (p.val * R.native.K.subtype j * R.native.K.subtype b) w =
      u.frame.native.char ψ p * S.compact (L.τ (R.native.K.subtype b) w) j := by
  rw [atGroup_apply,map_mul]
  exact S.formula _ p j

include C in
theorem group_regular (hψ : Continuous ψ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X → R.G}
    (hx : Continuous x) (hs : ContDiff ℝ ∞ (m.T ∘ x)) (w : L.X) :
    ContDiff ℝ ∞ (fun z ↦ atGroup S (x z) w) := by
  exact smooth_from_compact C m hψ ((S.full _).mp (Set.mem_range_self w)).1
    (W := fun g ↦ atGroup S g w) (S.formula w) hx hs

end Directional

end BMSZ.Theory.GoodIntegral
