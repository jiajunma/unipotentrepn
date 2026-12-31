import CombUnipotent.Theory.GoodIntegralActualTransfer

/-! # The joint domain demands exactly the two separate groups of theorems -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open SiegelEndpoint (endpoint)
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (f : FrameChoices b hAtlas t h F) (c : CharacterCycles b hAtlas t h F)

theorem combined_normalized_center_iff :
    LocalData.NormalizedCenterOn (combined b hAtlas t h F f c) ↔
      LocalData.NormalizedCenterOn D ∧ LocalData.NormalizedCenterOn (selected b hAtlas t h F f c) := by
  constructor
  · exact fun w ↦ ⟨fun r a ↦ w r (.inl a), fun r a ↦ w r (.inr a)⟩
  exact fun ⟨a,d⟩ {_} r e ↦ Or.elim e (a r) (d r)

theorem combined_induced_support_iff :
    LocalData.InducedSupportOn (combined b hAtlas t h F f c) ↔
      LocalData.InducedSupportOn D ∧ LocalData.InducedSupportOn (selected b hAtlas t h F f c) := by
  constructor
  · exact fun w ↦ ⟨fun r a ↦ w r (.inl a), fun r a ↦ w r (.inr a)⟩
  exact fun ⟨a,d⟩ {_} r e ↦ Or.elim e (a r) (d r)

theorem combined_schmid_vilonen_iff :
    LocalData.SchmidVilonenOn (combined b hAtlas t h F f c) ↔
      LocalData.SchmidVilonenOn D ∧ LocalData.SchmidVilonenOn (selected b hAtlas t h F f c) := by
  constructor
  · exact fun w ↦ ⟨fun r a ↦ w r (.inl a), fun r a ↦ w r (.inr a)⟩
  exact fun ⟨a,d⟩ r e ↦ Or.elim e (a r) (d r)

theorem combined_wavefront_induction_iff :
    LocalData.WavefrontInductionOn (combined b hAtlas t h F f c) ↔
      LocalData.WavefrontInductionOn D ∧ LocalData.WavefrontInductionOn (selected b hAtlas t h F f c) := by
  constructor
  · exact fun w ↦ ⟨fun r a ↦ w r (.inl a), fun r a ↦ w r (.inr a)⟩
  exact fun ⟨a,d⟩ r e ↦ Or.elim e (a r) (d r)

end BMSZ.Theory.GoodIntegral.Actual
