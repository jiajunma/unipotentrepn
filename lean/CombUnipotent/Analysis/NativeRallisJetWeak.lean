import CombUnipotent.Theory.GoodIntegralInducedFixed
import CombUnipotent.Theory.GoodIntegralInducedGlobal
import CombUnipotent.Analysis.NativeRallisJetEmbedding
import CombUnipotent.Analysis.NativeRallisCompleteDoubling

/-! # Smooth action in the same two induced charts -/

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
set_option maxHeartbeats 1200000 in
theorem InducedCharts.weak (w : InducedCharts π σ u ψ Y) :
    (∀ y, Continuous fun g ↦ Y.τ g y) ∧ WeakOn Y.τ {d | Direction d} := by
  obtain ⟨p,hp,⟨c⟩⟩ := Schwartz.small_chart u
  cases w with
  | charts R _ _ _ _ =>
    have h := R.profiles.orbit R.probes R.right R.topology hp c u.C₂.cont
    have a := VectorDerivatives.target (S := UG) _ R.jet.derivative h
    refine ⟨a.orbit,InfinitesimalAction.weak ?_⟩
    intro d hd x
    obtain ⟨D,hD⟩ := a.along d hd
    exact ⟨D x,hD x⟩

end BMSZ.Theory.GoodIntegral.Directional
