import CombUnipotent.LeviExtension.FrameInclusion
import CombUnipotent.Theory.WavefrontHistorySource

/-! # Independent wavefront coefficients on the actual filtrations -/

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

variable (a : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  (h : Setup s xs q) (m : WavefrontRow.MatrixSupport Z u ρ)
  (x : real_source u) (y : real_target u)

/-- The two filtrations are witnesses already supplied by the source
assignment and the matrix support theorem. The two real cycles remain
independent of these choices. -/
def frame_pair : WavefrontRow.Pair Z u π ρ where
  source := x
  target := y
  L := WavefrontRow.previousLayers Z (k := k) a
  M := m.choose
  left := WavefrontRow.previous_good Z (k := k) a
  right := m.choose_spec.1

include h in
/-- The bound used for the target comparison does not require the
leading source cycle to be nonzero. -/
theorem frame_bound [SeparatingDual ℂ Y] :
    WavefrontRow.InductionBound (WavefrontRow.model Z u (frame_pair Z u a m x y)) :=
  WavefrontRow.actual_bound Z u _ h m

include a in
/-- At a nonzero source the matrix bound also implies the full support
inclusion. -/
theorem frame_inclusion [SeparatingDual ℂ Y] (hn : MYD.forget v ≠ 0)
    (b : WavefrontRow.MatrixSupport Z u ρ) :
    Weak.induction_inclusion u (Z.phase k).source (Z.phase i).target π ρ :=
  inclusion_of_matrix Z u (Weak.forgets _ _ a) hn b

end BMSZ.Theory.LeviExtension
