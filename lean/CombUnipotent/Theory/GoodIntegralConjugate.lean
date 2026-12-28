import CombUnipotent.Theory.GoodIntegralSamples
import CombUnipotent.Analysis.OpenCellRallisEquiv
import CombUnipotent.Analysis.IntegralCycleFamilyChartSections

/-! # Transport of directional tests to the conjugate principal series -/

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

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

local instance {E : Type} [UniformSpace E] : UniformSpace (Bar E) :=
  ‹UniformSpace E›

def opposite (L : Sections R) : Sections R where
  X := Bar L.X
  group := L.group
  comp := L.comp
  τ := {
    toFun g := Bar.transport (L.τ g)
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }

theorem opposite_weak (h : WeakOn L.τ {d | Direction d}) :
    WeakOn (opposite L).τ {d | Direction d} :=
  Bar.weak (E := L.X) (S := L.τ) h

theorem transport (S : ScalarSection u ψ L) (T : ScalarSection u ψ L')
    (h : WeakOn L.τ {d | Direction d}) : WeakOn L'.τ {d | Direction d} := by
  obtain ⟨e,_,he⟩ := S.identify T
  intro d hd x H
  obtain ⟨y,rfl⟩ := e.surjective x
  have hh := h d hd y (H.comp e.toContinuousLinearMap)
  simp only [Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,he] at hh
  exact hh

end Directional

end BMSZ.Theory.GoodIntegral
