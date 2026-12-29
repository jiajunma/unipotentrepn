import CombUnipotent.Analysis.NativeRallisOutputAction
import CombUnipotent.Analysis.NativeRallisSumLength
import CombUnipotent.Analysis.NativeRallisJetImages

/-! # Automatic closed images for the upper integral sum in the small induction -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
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
namespace RallisRange


namespace Rows

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
    (Z : Rows s xs q A U R)

  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ E] [T2Space E] [PolynormableSpace ℂ H]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

theorem family_images {d : A.CoverData} {δ : U.CoverData}
    {F : Family A U R s xs q} {k : Cases s xs} {v : F.Coordinates k}
    {ψ : v.frame.native.large →* ℂ} (hψ : v.frame.native.Natural ψ)
    {Y : Sections U} (hY : InducedCharts π σ v ψ Y) (a : CasselmanWallach d π)
    {I : Type} [Fintype I] {X : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalAddGroup (X i)]
    {t : ∀ i, U.G →* (X i →L[ℂ] X i)} (b : ∀ i, CasselmanWallach δ (t i)) :
    ClosedImages (piAct fun i ↦ ⇑(t i)) Y.τ :=
  hY.closed_images hψ a (HarishChandra.family_length b)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
theorem sum_images {d : A.CoverData} {δ : U.CoverData}
    (F : Family A U R s xs q) (T : F.Iterates π B μ) {k : Cases s xs} {v : F.Coordinates k}
    {ψ : v.frame.native.large →* ℂ} (hψ : v.frame.native.Natural ψ)
    {Y : Sections U} (hY : InducedCharts π σ v ψ Y) (a : CasselmanWallach d π)
    (b : ∀ i, CasselmanWallach δ (F.outputAction T i)) :
    ClosedImages (piAct (F.output T)) Y.τ := by
  have he : F.output T = fun i ↦ ⇑(F.outputAction T i) := by
    funext i g
    exact (F.outputAction_apply T i g).symm
  rw [he]
  exact family_images (X := F.OutputSpace T) (t := F.outputAction T) hψ hY a b

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
