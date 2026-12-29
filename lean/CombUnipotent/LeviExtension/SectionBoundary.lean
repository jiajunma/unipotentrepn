import CombUnipotent.LeviExtension.SmallerQuotient
import CombUnipotent.Analysis.NativeRallisResidual

/-! # The quaternionic boundary in the doubled family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open OscillatorChoice.Rallis Family Family.SiegelFactors Directional
open Moment.Cycle.Stabilizer.FamilyBounds
open ClassicalGroup.RallisRange

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}
  [PolynormableSpace ℂ E] [FirstCountableTopology E]

variable (F : Family A U R s xs q)

set_option maxHeartbeats 750000 in
/-- A boundary quotient of the family has zero weak contribution
whenever its smaller full lifts have the required orbit bounds. -/
theorem on_boundary (h : Setup s xs q) (hc : s = .Cstar) (k : Cases s xs)
    (W : F.Residue (Lower xs)) {Y : Sections U}
    {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : U.G → X →L[ℂ] X} {α β : SYD.Cycle}
    (hA : F.W.Filtered (U.native.paths (F.phase k).target.finite)
      U.native.K.subtype (Cycle.orbitRanks U.space (doubledOrbit s xs (q.1+q.2))))
    (hl : ∀ j, FamilyBounds.Lower.Howe W π j)
    (hx : F.W.has t α) (hy : F.W.has Y.τ β)
    (hq : ThirdQuotient t Y.τ (piAct (fun j ↦ ⇑(W.lifts π j)))) :
    α = β := by
  have hv : F.W.Visible (U.native.paths (F.phase k).target.finite) U.native.K.subtype
      (doubledOrbit s xs (q.1+q.2)) := hA.visible
  have ht (j) := FamilyBounds.Lower.smaller W π hc (F.phase k).target j (hl j)
  have eq := smaller_quotient (A := F.W) (i := U.native.K.subtype) (J := Lower xs)
    (t := t) (r := Y.τ) (dk := U.dk) (π := π) (H := fun j ↦ (W.H j).G)
    (B := fun j ↦ (W.d j).first) (C := fun j ↦ (W.d j).second) h hc
    continuous_subtypeVal hv ht hx hy hq
  exact eq

end BMSZ.Theory.LeviExtension
