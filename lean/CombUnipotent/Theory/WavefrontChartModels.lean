import CombUnipotent.Theory.WavefrontRealizedChart

/-! # The integral catalog from representatives of the section models -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open GoodIntegral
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

variable {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] {M : Models} (B : Catalog D M)
  (r : M.Registered) (u : LieModels B)

theorem Realizations.catalog (groups : Groups B)
    (stages : ∀ {xs : DualPart} (p : Paint xs), B.stages.obj p ∈ D.globalizations)
    (charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (B.stages.obj p).sig.dim),
      ∃ (m : GoodOscillator.Row (M.tensors r.stable) (B.coordinates r groups.pairs) p hd)
        (h : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
          ((Catalog.category r groups.smooth).continuous_neg (Catalog.components r groups.smooth)))
        (P : m.Z.family.SiegelFactors),
        let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
        Realizations q P) :
    GoodIntegral.PlaneData B r u := by
  refine ⟨groups,stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,P,g⟩ := charts p hd
  exact ⟨m,h,P,Realizations.plane _ _ g⟩

end BMSZ.Theory.WavefrontRow
