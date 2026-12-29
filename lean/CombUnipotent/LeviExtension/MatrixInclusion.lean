import CombUnipotent.LeviExtension.SupportPoint
import CombUnipotent.Theory.WavefrontFrame

/-! # Full support from the middle orbit and a matrix bound -/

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
  {ys : DualPart} {c : BMSZ.Orbit.SYD.Cycle} {d : S.CoverData}

/-- Express the frame containment on the canonical associated
variety. Any good target filtration gives the same point set. -/
theorem variety_of_matrix [SeparatingDual ℂ Y] (m : WavefrontRow.MatrixSupport Z u ρ) :
    Weak.variety (Z.phase i).target ρ ⊆ Counting.inducedVariety U.space U.sig.kind
      u.split.flag (DualPart.momentDescent xs (q.1+q.2)) [finrank ℂ u.split.flag] := by
  obtain ⟨N,g,hN⟩ := m
  rwa [Weak.variety_eq (d := (Z.phase i).target) g]

/-- A source point of the middle type gives the full support inclusion
from the weaker condition that depends only on the two shapes. -/
theorem inclusion_of_matrix [SeparatingDual ℂ Y]
    (w : (Weak.actual (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π c)
    (hn : c ≠ 0) (m : WavefrontRow.MatrixSupport Z u ρ) :
    Weak.induction_inclusion u (Z.phase k).source (Z.phase i).target π ρ :=
  (variety_of_matrix Z u m).trans (saturation_of_visible Z u w hn)

end BMSZ.Theory.LeviExtension
