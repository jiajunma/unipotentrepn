import CombUnipotent.Theory.GoodIntegralFullIntegral
import CombUnipotent.Theory.GoodIntegralFullBound

/-! # The actual scalar and small section spaces yield a surjective map -/

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace FullBound
open Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

open Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open Analysis.OpenCell Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

variable {Z} {k : Cases s xs} {u : Z.family.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections RG} {Y : Sections UG}
open Analysis.SectionTen.Moment Orbit Orbit.MYD Analysis.Symplectic Analysis.Heisenberg
attribute [local instance] conjugateGroup

set_option maxHeartbeats 1900000 in
/-- The open orbit gives a quotient for each small section model individually. -/
theorem image
    (hsetup : Setup s xs q)
    (ht : A.cycle ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : A.toClassicalGroup.CoverData)
    (ha : (assignment a (DualPart.momentDescent xs (q.1+q.2))).has X.π A.cycle)
    (r : Result X) (b : Witness X) (htop : Bar.Sobolev b) (hexp : Bar.Exponentials A)
    (hg : RadialGrowth.Uniform (RadialGrowth.weight A.native.coord) X.π)
    (hβ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < A.order)
    (hψ : u.frame.native.Natural ψ) (S : ScalarSection u ψ L)
    (g : SmallSections Z X u ψ Y) : Image Z.family X.π L Y := by
  obtain ⟨hL,_,hp⟩ := on_chart hsetup ht a ha r b htop hexp hg hβ hψ
    (g.geometry hψ S (fun {_} _ _ _ _ ↦ Unit) ())
  let := hL.add
  let := hL.mod
  let := hL.top
  exact image_of_tests Z.family (J := Bar.pair b) (b := hL.Q) hp

end FullBound

end BMSZ.Theory.GoodIntegral
