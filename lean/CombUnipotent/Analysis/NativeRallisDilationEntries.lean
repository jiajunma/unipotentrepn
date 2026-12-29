import CombUnipotent.Theory.GoodIntegralOscillatorTubeFiniteBlock
import CombUnipotent.Analysis.NativeRallisDilationGraph

/-! # Compact-finite entries and the determinant of the first block -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

open OscillatorChoice.Rallis
open Tube (FiniteFunction)

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

theorem entries (T : R.V →ₗ[ℂ] (ι → ℂ)) (i j : ι) :
    FiniteFunction (fun x : R.native.K ↦ (graph e).block T x.val i j) := by
  simp only [SiegelGraph.Frame.entry]
  exact Tube.GradeBasis.coefficient ((LinearMap.proj i).comp T) _

theorem block_cont (T : R.V →ₗ[ℂ] (ι → ℂ)) :
    Continuous (fun x : R.native.K ↦ (graph e).block T x.val) := by
  exact continuous_matrix fun i j ↦ (entries e T i j).cont

theorem top_cont : Continuous (fun x : R.native.K ↦ top e x.val) :=
  block_cont e (graph e).top

theorem bottom_cont : Continuous (fun x : R.native.K ↦ bottom e x.val) :=
  block_cont e (graph e).bottom

def height (x : R.native.K) : ℝ := ‖(top e x.val).det‖

theorem det_finite : FiniteFunction (fun x : R.native.K ↦ (top e x.val).det) :=
  Tube.FiniteFunction.determinant (M := fun x : R.native.K ↦ top e x.val)
    (entries e (graph e).top)

theorem height_cont : Continuous (height e) := (det_finite e).cont.norm

theorem height_one : height e 1 = 1 := by
  rw [height,Subgroup.coe_one,top_one,Matrix.det_one,norm_one]

theorem height_nonneg (x : R.native.K) : 0 ≤ height e x := norm_nonneg _

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
