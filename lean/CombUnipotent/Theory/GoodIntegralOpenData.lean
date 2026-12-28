import CombUnipotent.Theory.GoodIntegralOpenCells

/-! # The integral comparison from the native flags, using only small-group sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic

open GoodCoinvariant GoodParameter GoodOscillator

variable {D : LocalData} [LocalAssumptions D] {M : Models} (B : Catalog D M)
  (r : M.Registered D) (u : LieModels B)

/-- Catalog input without an ambient scalar action or a reciprocal
model. No paired values or differential-order operators are supplied. -/
structure OpenData : Prop where
  groups : Groups B
  stages : ∀ {xs : DualPart} (p : Paint xs), B.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (B.stages.obj p).sig.dim),
    ∃ (m : GoodOscillator.Row (M.tensors r.stable) (B.coordinates r groups.pairs) p hd)
      (h : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
        ((Catalog.category r groups.smooth).continuous_neg (Catalog.components r groups.smooth)))
      (k : _) (v : m.Z.family.Coordinates k),
      let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
      Compared q v ∧ OpenCells q v ∧ Representatives q (nativeFactors q v)

namespace OpenData
variable {B r u} (v : OpenData B r u)
include v

theorem comparison : PlaneData B r u := by
  refine Realizations.catalog B r u v.groups v.stages ?_
  intro xs x p hd
  obtain ⟨m,h,k,a,e,g,t⟩ := v.charts p hd
  let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
  exact ⟨m,h,Sources.registered q a e (OpenCells.native q a g t)⟩

theorem siegel : GoodSiegel.Data B r := v.comparison.siegel

theorem integrals : v.siegel.Integrals v.siegel.parabolic.registered.plan :=
  v.siegel.integrals

end OpenData
end BMSZ.Theory.GoodIntegral
