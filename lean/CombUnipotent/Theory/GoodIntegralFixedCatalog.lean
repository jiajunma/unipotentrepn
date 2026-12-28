import CombUnipotent.Theory.GoodIntegralFixedTargets

/-! # The integral classification from target comparisons on actual section spaces -/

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

/-- The chosen geometric realization may differ from every analytic
model used in the recursion. Only its predecessor must belong to the
same tower. The section on it may be taken from `OpenCells` as well. -/
theorem FixedData.of_targets (groups : Groups B)
    (stages : ∀ {xs : DualPart} (p : Paint xs), B.stages.obj p ∈ D.globalizations)
    (charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))
      (hd : 2 ≤ (B.stages.obj p).sig.dim),
      ∃ (m : GoodOscillator.Row (M.tensors r.stable) (B.coordinates r groups.pairs) p hd)
        (h : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
          ((Catalog.category r groups.smooth).continuous_neg (Catalog.components r groups.smooth)))
        (k : _) (v : m.Z.family.Coordinates k),
        let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
        Compared q v ∧
          RegisteredTargets q v (B.covers p.tail) (B.cycles p.tail)) : FixedData B r u := by
  refine ⟨groups,stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,k,v,e,f⟩ := charts p hd
  let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
  exact ⟨m,h,k,v,e,f.once q v (B.covers p.tail) (B.cycles p.tail)⟩

end BMSZ.Theory.GoodIntegral
