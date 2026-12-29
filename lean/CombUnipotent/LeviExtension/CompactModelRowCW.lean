import CombUnipotent.LeviExtension.CompactModelRowComparison
import CombUnipotent.Analysis.NativeAdmissible

/-! # Normalized compact induction from a Casselman--Wallach coefficient -/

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

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem InducedCharts.compact_of_cw (w : InducedCharts π σ u ψ Y)
    (c : SiegelCharacter u ψ ν) (a : CasselmanWallach d π) :
    ∃ e : finiteSpace UG.native.K.subtype Y.τ ≃ₗ[ℂ]
          chartInvariants UG.native.K u.frame.embedding u.frame.native.W.small.subtype
            (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) π AG.native.K,
      ∀ (x : finiteSpace UG.native.K.subtype Y.τ) (k l : UG.native.K),
        sectionTensor UG.native.K (WavefrontRow.Incidence.Germs.action π)
          AG.native.K.subtype (e ⟨Y.τ k x.val,compact_stable k x.val x.prop⟩).val l =
        sectionTensor UG.native.K (WavefrontRow.Incidence.Germs.action π)
          AG.native.K.subtype (e x).val (l*k) := by
  obtain ⟨D,h⟩ := a.length
  exact w.compact_realization c a.strong (NativeCoordinates.in_matrix u.first a.growth)
    h.countable

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem SiegelCharacter.compact_of_cw (c : SiegelCharacter u ψ ν)
    (a : CasselmanWallach d π)
    (w : InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y) :
    ∃ e : finiteSpace UG.native.K.subtype Y.τ ≃ₗ[ℂ]
          chartInvariants UG.native.K u.frame.embedding u.frame.native.W.small.subtype
            (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) (c.diagonal.twist π) AG.native.K,
      ∀ (x : finiteSpace UG.native.K.subtype Y.τ) (k l : UG.native.K),
        sectionTensor UG.native.K (WavefrontRow.Incidence.Germs.action (c.diagonal.twist π))
          AG.native.K.subtype (e ⟨Y.τ k x.val,compact_stable k x.val x.prop⟩).val l =
        sectionTensor UG.native.K (WavefrontRow.Incidence.Germs.action (c.diagonal.twist π))
          AG.native.K.subtype (e x).val (l*k) := by
  obtain ⟨D,h⟩ := a.length
  exact w.compact_realization c (c.diagonal.strong π a.strong)
    (chart_twist_moderate c.diagonal π (NativeCoordinates.in_matrix u.first a.growth))
    (chart_twist_types c.diagonal π _ h.countable)

end BMSZ.Theory.GoodIntegral.Directional
