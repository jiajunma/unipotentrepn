import CombUnipotent.Theory.GoodIntegralCompactGraphFull
import CombUnipotent.Theory.GoodIntegralCompactGraphClosed

/-! # Existence of the normalized principal section model from the inducing character -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

/-- The compact picture of the normalized induction exists for every
continuous character of the actual Siegel parabolic. Its topology is
built from all invariant derivatives in finitely many directions. -/
theorem normalized_exists (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ)
    (hψ : Continuous ψ) : ∃ L : Sections R, Nonempty (ScalarSection u ψ L) := by
  obtain ⟨D,hD⟩ := compact_directions u
  let P := u.frame.native.large.comap R.native.K.subtype
  let a : P →* ℂ := Extension.restriction R.native.K.subtype (u.frame.native.char ψ)
  let : Finite ↥D := hD.1.to_subtype
  let T := CompactJet.graph D P a
  let : IsUniformAddGroup ↥T := .comap T.toAddSubgroup.subtype
  have hc : IsClosed (T : Set (List ↥D → C(R.native.K,ℂ))) :=
    CompactJet.graph_closed hD.2.1
  have : CompleteSpace ↥T := hc.isComplete.completeSpace_coe
  have : FirstCountableTopology ↥T :=
    TopologicalSpace.firstCountableTopology_induced _ (List ↥D → C(R.native.K,ℂ)) Subtype.val
  let B : CompactSeed u ψ ↥T :=
    ⟨CompactJet.read D P a,CompactJet.injective,CompactJet.full hD⟩
  exact ⟨B.model hψ,⟨B.series hψ⟩⟩

/-- A common choice for all continuous parameters. -/
def normalized (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ) (hψ : Continuous ψ) :
    Σ L : Sections R, ScalarSection u ψ L :=
  ⟨(normalized_exists u ψ hψ).choose,
    Classical.choice (normalized_exists u ψ hψ).choose_spec⟩

end Directional

end BMSZ.Theory.GoodIntegral
