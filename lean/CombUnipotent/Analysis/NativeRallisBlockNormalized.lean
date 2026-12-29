import CombUnipotent.Analysis.NativeRallisBlockSeries

/-! # Existence of smooth normalized scalar induction -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional.OnBlocks

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind}
  {F : BlockRow A U R s}
  {u : F.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

theorem compact_directions (u : F.Coordinates) :
    ∃ D : Set (ℝ → R.native.K), CompactJet.Detects D := by
  let p := u.frame.native
  have hd := F.d.defining u.C₀ u.C₃ (F.phase)
  obtain ⟨v,hv,⟨hv'⟩⟩ := p.forms.compact_chart p.space p.form p.splitCoordinates.image
    u.C₃.cont continuous_subtypeVal (hd.finite.preimage Subtype.val_injective.injOn)
    p.splitCoordinates.orthogonal
  have := FiniteDimensional.completeSpace ℝ ↥(p.forms.compactTangent p.space)
  exact CompactJet.finite_frame (R := (NativeCoordinates.action u.sum).comp R.native.K.subtype)
    (u.C₃.cont.comp continuous_subtypeVal) hv hv'

/-- The compact picture of the normalized induction exists for every
continuous character of the actual Siegel parabolic. Its topology is
built from all invariant derivatives in finitely many directions. -/
theorem normalized_exists (u : F.Coordinates) (ψ : u.frame.native.large →* ℂ)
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

end Directional.OnBlocks
end BMSZ.Theory.GoodIntegral
