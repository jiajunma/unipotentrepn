import CombUnipotent.Theory.GoodIntegralSectionChart
import CombUnipotent.Analysis.IntegralCycleFamilySiegelCharts

/-! # The infinitesimal data are checked once per Siegel character -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

open Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open Analysis.OpenCell Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

/-- A differential test on the registered scalar realization. Only in
the two quaternionic cases does the reciprocal require a second test. -/
structure ParameterTests (P : Z.family.SiegelFactors) : Prop where
  direct : ∀ j, InfinitesimalAction (P.series j).τ
  dual : s = .Cstar ∨ s = .Dstar → ∀ j,
    ∃ L : Sections RG, Nonempty (ScalarSection P.chart (reciprocal (P.ψ j)) L) ∧
      InfinitesimalAction L.τ

def Geometries (P : Z.family.SiegelFactors) (X : Smooth A) : Prop :=
  ∀ j, ∃ L Y, SectionGeometry Z X P.k P.chart (P.ψ j) L Y

variable {Z} {P : Z.family.SiegelFactors}

theorem parameters (h : s ≠ .Cstar) (h' : s ≠ .Dstar)
    (hd : ∀ j, InfinitesimalAction (P.series j).τ) :
    ParameterTests Z P :=
  ⟨hd,fun e ↦ False.elim (e.elim h h')⟩

theorem ParameterTests.scalar (h : ParameterTests Z P) (j : Characters s) :
    ScalarTests P.chart (P.ψ j) :=
  ⟨⟨_,⟨P.normalized j⟩,h.direct j⟩,fun hq ↦ h.dual hq j⟩

theorem ParameterTests.charts (h : ParameterTests Z P) (g : Geometries Z P X) :
    P.Charts Z X := by
  intro j
  obtain ⟨L,Y,z⟩ := g j
  exact ⟨L,Y,z.chart_of_tests (P.natural j) (h.scalar j)⟩

end Directional

end BMSZ.Theory.GoodIntegral
