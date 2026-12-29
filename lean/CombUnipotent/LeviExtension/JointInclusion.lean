import CombUnipotent.LeviExtension.FrameInclusion
import CombUnipotent.LeviExtension.DoublingFlag

/-! # Frame bounds and arbitrary extensions to the Levi -/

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
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y} {v : MarkedCycle}

variable {H L I R : Type} [Group H] [Group L] [Fintype I]
  [AddCommGroup R] [Module ℂ R] (b : R ≃ₗ[ℂ] u.split.flag)
  {p : S.G × H →* L} {τ : L →* (X →L[ℂ] X)}
  (r : WavefrontRow.Pair Z u (restriction p τ) ρ)
  {c : BMSZ.Orbit.SYD.Cycle}

/-- The full Levi comparison on the joint graded module. The action
on the multiplicity spaces is arbitrary. The vanishing of its symbols
is needed for the comparison with the actual joint support. -/
theorem joint_of_matrix [SeparatingDual ℂ X] [SeparatingDual ℂ Y]
    (w : (Weak.actual (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has
      (restriction p τ) c)
    (hn : c ≠ 0) (m : WavefrontRow.MatrixSupport Z u ρ) :
    SupportInclusion (flag u) (middle_equiv u) b r.L (Z.phase i).target ρ := by
  exact (inclusion_iff Z u b r).mpr (inclusion_of_matrix Z u w hn m)

/-- On a source carrying an associated cycle the required separation
of the dual follows from the assignment. -/
theorem joint_of_assignment [SeparatingDual ℂ Y]
    (w : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has
      (restriction p τ) v)
    (hn : MYD.forget v ≠ 0) (m : WavefrontRow.MatrixSupport Z u ρ) :
    SupportInclusion (flag u) (middle_equiv u) b r.L (Z.phase i).target ρ := by
  have := w.2.1.dual
  exact joint_of_matrix Z u b r (Weak.forgets _ _ w) hn m

end BMSZ.Theory.LeviExtension
