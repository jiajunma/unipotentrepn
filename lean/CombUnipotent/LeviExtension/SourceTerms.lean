import CombUnipotent.LeviExtension.MarkedFibre
import CombUnipotent.MYD.DoubleFormula

/-! # The input class and the second summand of Proposition 10.5(b) -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open Cycle Cycle.Stabilizer BMSZ.Orbit.MYD BMSZ.Orbit.SYD _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open BMSZ.Cayley.KS

variable {S U A : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams S U A s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y} {v : MarkedCycle}

variable {π : S.G →* (X →L[ℂ] X)}
    (w : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)

include w

theorem source_member :
    v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q := by
  have h := assignment_mem _ _ w
  rw [source_kind Z,S.native.matched.signature,Z.family.source] at h
  exact h

/-- In part (b) the second argument of the first geometric lift
is the actual cycle of the determinant twist. -/
theorem second_term (hc : s = .C ∨ s = .M) :
    letI := w.2.1.poly
    (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has
      ((Weak.unit S true).twist π) (_root_.ACResult.linearTwist (-1) (-1) v) := by
  have := w.2.1.poly
  apply Weak.determinant _ _ w
  rw [source_kind Z]
  rcases hc with rfl|rfl <;> decide

theorem four_formulas (h : Setup s xs q) :
    collect s xs.sum (twiceFormula s xs q) v = doubleFactor s • InducedWeak s xs q v :=
  MYD.prop_10_5_formula h.good h.part h.size h.row h.star_even (source_member (k := k) Z w)

end BMSZ.Theory.LeviExtension
