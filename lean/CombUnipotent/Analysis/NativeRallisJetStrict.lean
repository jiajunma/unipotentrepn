import CombUnipotent.Analysis.NativeRallisJetWeak
import CombUnipotent.Analysis.NativeRallisJetChart
import CombUnipotent.Analysis.NativeRallisCompleteDoubling

/-! # Closed images in the small induced chart -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
open Analysis.QuotientDual Analysis.Symplectic Orbit Orbit.MYD
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
variable {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)}
    {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ} {Y : Sections UG}

omit [FirstCountableTopology E] [CompleteSpace E]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
set_option maxHeartbeats 800000 in
theorem InducedCharts.closed {d : AG.CoverData} {δ : UG.CoverData}
    (hψ : u.frame.native.Natural ψ) (w : InducedCharts π σ u ψ Y)
    (a : CasselmanWallach d π)
    {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {ρ : UG.G →* (X →L[ℂ] X)} (b : CasselmanWallach δ ρ)
    (T : X →L[ℂ] Y.X) (hi : Function.Injective T)
    (he : ∀ g x, T (ρ g x) = Y.τ g (T x)) :
    IsClosed (Set.range T) := by
  obtain ⟨p,hp⟩ := BMSZ.Howe.Scale.orbit_norm a
  obtain ⟨r,hr⟩ := w.norm hψ p hp
  obtain ⟨hs,hw⟩ := w.weak
  exact InducedEstimate.closed b hs hw r hr T hi he


end BMSZ.Theory.GoodIntegral.Directional
