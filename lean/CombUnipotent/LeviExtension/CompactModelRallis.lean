import CombUnipotent.LeviExtension.CompactModelRowCW
import CombUnipotent.LeviExtension.CompactModelAction

/-! # The compact module of an actual Rallis induction -/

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

open Symplectic QuotientDual StarExact StarExact.IntegralTests
variable {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {Y : Sections UG}

variable {ν : ℝ}
  {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}

open LeviExtension StarExact.Decay HarishChandra

variable {d : AG.CoverData}

open WavefrontRow.Incidence.Germs

/-- The compact tensors for (7.21) with its specified small character. -/
abbrev rallisTensors (u : Z.Coordinates k) (ψ : u.frame.native.large →* ℂ)
    (π : AG.G →* (E →L[ℂ] E)) :=
  chartInvariants UG.native.K u.frame.embedding u.frame.native.W.small.subtype
    (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) π AG.native.K

/-- The action comes from the first tensor factor by right translation. -/
def rallisAction (u : Z.Coordinates k) (ψ : u.frame.native.large →* ℂ)
    (π : AG.G →* (E →L[ℂ] E)) :
    UG.native.K →* Module.End ℂ (rallisTensors u ψ π) :=
  chartAction UG.native.K u.frame.embedding u.frame.native.W.small.subtype
    (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) π AG.native.K

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
set_option maxHeartbeats 1600000 in
/-- Compact restriction for every section model with the prescribed
Rallis character. No associated cycle formula or growth threshold for
the doubling integral is needed. -/
theorem InducedCharts.rallis_equiv (w : InducedCharts π σ u ψ Y)
    (hψ : u.frame.native.Natural ψ) (a : CasselmanWallach d π) :
    ∃ e : finiteSpace UG.native.K.subtype Y.τ ≃ₗ[ℂ] rallisTensors u ψ π,
      ∀ k x, e (compactPart UG.native.K.subtype Y.τ k x) = rallisAction u ψ π k (e x) := by
  obtain ⟨e,h⟩ := w.compact_of_cw (SiegelCharacter.of_natural hψ) a
  exact ⟨e,(chartAction_iff e).mpr h⟩

end BMSZ.Theory.GoodIntegral.Directional
