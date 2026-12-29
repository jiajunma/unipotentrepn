import CombUnipotent.Analysis.NativeRallisBoundaryComparison
import CombUnipotent.Analysis.NativeRallisBoundaryQuotient

/-! # The third quotient contributes nothing at the doubled orbit -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open StarExact StarExact.IntegralTests Theory.GoodIntegral
open scoped Classical Fibres

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type} (Z : F.Residue I)
  (h : Setup s xs q) (hc : s = .Cstar) (i : Cases s xs)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : A.G →* (E →L[ℂ] E)} {d : A.CoverData} {v : MarkedCycle}
  (ha : (assignment d (DualPart.momentDescent xs (q.1+q.2))).has π v)

variable [Fintype I] {Y : Sections U}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : U.G → X →L[ℂ] X} {α : Orbit.SYD.Cycle}

include h hc i ha

set_option maxHeartbeats 700000 in
/-- The marked class survives on the full section space, even if the
class on the upper images has repeated constituents. -/
theorem third_assigned (u : U.CoverData) {τ : U.G →* (X →L[ℂ] X)} {x : MarkedCycle}
    (hx : (assignment u (doubledOrbit s xs (q.1+q.2))).has τ x)
    (hy : Theory.GoodOscillator.WeakAction (S := U) Y.τ)
    (hg : InductionStep.Genuine U.native.defining Y.τ)
    (hq : ThirdQuotient τ Y.τ (piAct fun j ↦ ⇑(Z.lifts π j))) :
    (assignment u (doubledOrbit s xs (q.1+q.2))).has Y.τ x := by
  refine compare_marked (P := Residual.lowerSpace Z π) (Y := Y)
    (s := piAct fun j ↦ ⇑(Z.lifts π j)) ?_ hx hy hg hq
  intro V _ _ _ _ _ r p hp hep
  exact quotient_strict Z h hc i ha u (Y := V) (r := r) p hp hep

/-- Compute the weak reading on a genuine middle action. Only the
upper image is required to have a reading in advance. -/
theorem third_reading (u : U.CoverData)
    (hx : (Weak.actual u (doubledOrbit s xs (q.1+q.2))).has t α)
    (hy : Theory.GoodOscillator.WeakAction (S := U) Y.τ)
    (hg : InductionStep.Genuine U.native.defining Y.τ)
    (hq : ThirdQuotient t Y.τ (piAct fun j ↦ ⇑(Z.lifts π j))) :
    (Weak.actual u (doubledOrbit s xs (q.1+q.2))).has Y.τ α := by
  refine compare_weak (P := Residual.lowerSpace Z π) (Y := Y)
    (s := piAct fun j ↦ ⇑(Z.lifts π j)) ?_ hx hy hg hq
  intro V _ _ _ _ _ r p hp hep
  exact quotient_strict Z h hc i ha u (Y := V) (r := r) p hp hep

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
