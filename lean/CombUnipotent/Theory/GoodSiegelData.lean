import CombUnipotent.Theory.GoodSiegelChart
import CombUnipotent.Theory.GoodSobolevApplication

/-! # From a single registered decomposition on each row to all principal comparisons -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

namespace GoodSiegel

variable {D : LocalData} [LocalAssumptions D] {M : Models} (b : Catalog D M)
  (r : M.Registered D)

/-- Each doubled oscillator family has one registered set of ordinary
principal series. Only the accompanying sections vary with the
preceding smooth source. -/
structure Data : Prop where
  groups : Groups b
  velocity : GoodDirections.Velocities b
  stages : ∀ {xs : DualPart} (p : Paint xs), b.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    ∃ (m : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r groups.pairs)
      ((Catalog.category r groups.smooth).continuous_neg
        (Catalog.components r groups.smooth)) p hd)
      (P : m.Z.family.SiegelFactors), m.problem P ∈ D.siegel ∧ m.Sections P .fixed

namespace Data
variable {b r} (m : Data b r)

include m

theorem sobolev : GoodSobolev.Data b r := by
  refine ⟨m.groups,m.velocity,fun p ↦ LocalAssumptions.globalization _ (m.stages p),?_⟩
  intro xs x p hd
  obtain ⟨z,P,h,g⟩ := m.charts p hd
  exact ⟨z.chartAt P h g⟩

theorem parabolic : GoodParabolic.Data b r := m.sobolev.parabolic

theorem row (k : Parameter) (w : b.Wall r k) : Paper.Row (GoodPrimitive.Data.scope b r)
    (b.Special r k) (Construction.count k.xs k.s k.z) :=
  m.parabolic.row k w

end Data
end GoodSiegel

end BMSZ.Theory
