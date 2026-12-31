import CombUnipotent.Theory.GoodIntegralFixedChart
import CombUnipotent.Theory.GoodIntegralOpenData

/-! # One cycle calculation per row of the parabolic tower -/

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

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models} (B : Catalog D M)
  (r : M.Registered) (u : LieModels B)

/-- The analytic test runs only on the prescribed prefixes. One
comparison of induced cycles suffices for each character of each row. -/
structure FixedData : Prop where
  groups : Groups B
  stages : ∀ {xs : DualPart} (p : Paint xs), B.stages.obj p ∈ D.globalizations
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (B.stages.obj p).sig.dim),
    ∃ (m : GoodOscillator.Row (M.tensors r.stable) (B.coordinates r groups.pairs) p hd)
      (h : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
        ((Catalog.category r groups.smooth).continuous_neg (Catalog.components r groups.smooth)))
      (k : _) (v : m.Z.family.Coordinates k),
      let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
      Once q (nativeFactors q v)

omit hCharacterAction hPrimitive hSchmidVilonen hWavefrontInduction hSmoothVectors in
theorem OpenData.fixed (v : OpenData B r u) : FixedData B r u := by
  refine ⟨v.groups,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,k,a,t⟩ := v.charts p hd
  let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
  exact ⟨m,h,k,a,Once.full q (nativeFactors q a)
    (Representatives.signed q (nativeFactors q a) t)⟩

namespace FixedData
variable {B r u} (v : FixedData B r u)
include v

omit hCharacterAction hPrimitive hSmoothVectors in
theorem oscillator : GoodOscillator.Data B r u := by
  refine ⟨v.groups,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,k,a,t⟩ := v.charts p hd
  let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
  obtain ⟨P,hP⟩ := Compared.fixed_sections q a (fixed_cells q a) t (fun p ↦ B.covers p)
  exact ⟨m,h,P,hP⟩

omit hCharacterAction hPrimitive hSmoothVectors in
theorem siegel : GoodSiegel.Data B r := v.oscillator.siegel

theorem integrals :
    v.siegel.IntegralCycles v.siegel.parabolic.registered.plan :=
  v.siegel.integral_cycles

end FixedData

end BMSZ.Theory.GoodIntegral
