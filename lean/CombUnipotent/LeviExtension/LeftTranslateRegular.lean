import CombUnipotent.LeviExtension.RestrictionRegular
import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Regularity of a single left translate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V} {s : Cover G Q}

/-- Left translation preserves the vector module on the full cover. -/
theorem left_translate_regular (hs : ClassicalCover s) (a : G) {x : G → U}
    (hx : x ∈ regular (CoverRing.ring s) U) :
    (fun g ↦ x (a * g)) ∈ regular (CoverRing.ring s) U := by
  unfold regular at hx
  induction hx using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    exact Submodule.subset_span ⟨u, rfl⟩
  | zero => exact (regular (CoverRing.ring s) U).zero_mem
  | add f g _ _ hf hg => exact (regular (CoverRing.ring s) U).add_mem hf hg
  | smul b f _ hf =>
    exact (regular (CoverRing.ring s) U).smul_mem
      ⟨_, regular_translate hs a b.prop⟩ hf

end BMSZ.Theory.LeviExtension.CompactBase
