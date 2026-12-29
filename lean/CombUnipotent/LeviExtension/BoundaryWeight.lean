import CombUnipotent.LeviExtension.WeightSeparation
import CombUnipotent.Analysis.NativeRallisResidual

/-! # The open weight across the smaller full lifts of the family -/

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

variable {B : Type} [CommRing B]

set_option maxHeartbeats 900000 in
/-- Apply the strict rank gap to the actual smaller lifts and the
quotient of the normalized section by the closed upper image. -/
theorem boundary_weight (h : Setup s xs q) (hc : s = .Cstar) (k : Cases s xs)
    (W : F.Residue (Lower xs)) {Y : Sections U}
    {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : U.G → X →L[ℂ] X} {α : SYD.Cycle}
    (hW : F.W = Weak.actual (F.phase k).target (doubledOrbit s xs (q.1+q.2)))
    (hg : InductionStep.Genuine U.native.defining Y.τ)
    (hr : ∀ y, Continuous fun g ↦ Y.τ g y)
    {G : Layers U.V Y.X}
    (hG : Layers.Good (U.native.paths (F.phase k).target.finite) U.native.K.subtype Y.τ G)
    (hl : ∀ j, FamilyBounds.Lower.Howe W π j)
    (hx : F.W.has t α)
    (hq : ThirdQuotient t Y.τ (piAct (fun j ↦ ⇑(W.lifts π j))))
    (w : SYD.Point → B) :
    orbit_weight w α =
      fibre_weight (Moment.Cycle.orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) w G.Gr := by
  have ht (j) := FamilyBounds.Lower.smaller W π hc (F.phase k).target j (hl j)
  have ct : Continuous fun k ↦ (U.native.K.subtype k)⁻¹ := continuous_subtypeVal.inv
  exact weight_separation (F.phase k).target xs (σ := fun j ↦ ⇑(W.lifts π j))
    h hc ht
    (fun j ↦ Two.smaller_strong π (W.d j).first (W.d j).second ct)
    (fun j ↦ Two.smaller_accepts π (W.d j).first (W.d j).second ct)
    (fun j ↦ Two.smaller_dual π (W.d j).first (W.d j).second)
    (hW ▸ hx) hg hr hG hq w

end BMSZ.Theory.LeviExtension
