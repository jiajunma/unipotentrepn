import CombUnipotent.Analysis.NativeRallisOpen
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionTransfer

/-! # Genuineness of the actual induced model on every natural chart -/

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
open Analysis.SectionTen.Moment
variable {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {μ : ℝ} (r : SmoothPair AG π σ B) (h : Setup s xs q)
  (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
variable {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections RG} {Y : Sections UG}

omit [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem InducedCharts.genuine (hψ : u.frame.native.Natural ψ)
    (w : InducedCharts π σ u ψ Y) : Genuine UG.native.defining Y.τ := by
  cases w with
  | charts P _ _ _ _ =>
    exact Family.genuine_target u ψ hψ.genuine P.right P.equivariance

end BMSZ.Theory.GoodIntegral.Directional
