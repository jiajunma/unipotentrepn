import CombUnipotent.Analysis.NativeRallisFixedSequence
import CombUnipotent.Analysis.NativeRallisPaper

/-! # The normalized open-orbit comparison at arbitrary residual rank -/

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
  {μ : ℝ} (r : SmoothPair AG π σ B)
  (h : ActualMargins.Split (Z.S k).sig AG.sig UG.sig (kappa s xs.sum (q.1+q.2)))
  (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
variable {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections RG} {Y : Sections UG}

include h r hb hμ

theorem InducedCharts.integral_of_split (hψ : u.frame.native.Natural ψ)
    (S : ScalarSection u ψ L) (w : InducedCharts π σ u ψ Y) :
    Z.IntegralData π B L Y := by
  obtain ⟨L',⟨S'⟩⟩ := reciprocal_exists S hψ.continuous
  have hmax := (SiegelCharacter.on_plane u).1
  have hβ := (parameter_gap h.src _ _).mpr hμ
  rw [Z.kind] at hβ
  let c := SiegelCharacter.of_natural hψ
  have hw : InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y := by
    rw [SiegelCharacter.twist_of_natural hψ,SiegelCharacter.twist_of_natural hψ]
    exact w
  exact (c.compare r hmax h.target hb hβ S S' hw).integralData

/-- Both models are computed before using any decomposition of the
principal series. -/
theorem theorem_7_5_of_split (hψ : u.frame.native.Natural ψ) (S : ScalarSection u ψ L) :
    ∃ Y, InducedCharts π σ u ψ Y ∧ Z.IntegralData π B L Y := by
  obtain ⟨Y,hY⟩ := target_exists π σ hψ
  exact ⟨Y,hY,hY.integral_of_split r h hb hμ hψ S⟩

end BMSZ.Theory.GoodIntegral.Directional
