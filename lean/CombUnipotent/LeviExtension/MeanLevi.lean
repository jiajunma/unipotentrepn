import CombUnipotent.LeviExtension.MeanClosed
import CombUnipotent.LeviExtension.MeanCompact
import CombUnipotent.LeviExtension.MeanRegular

/-! # A mean whose regular coefficients descend to the split orbit -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit

variable {G : Type} [Group G] {s : Cover G Q}

theorem levi_mean (hs : ClassicalCover s) {H : Subgroup G}
    (hl : levi s E ⊓ s.realCompact ≤ H) :
    ∃ R : Dual ℂ (H → ℂ), (∀ c, R (fun _ ↦ c) = c) ∧
      ∀ f ∈ CoverRing.ring s, averaged R f ∈ orbitAlgebra s (grading hE) := by
  obtain ⟨_,_,_,_,_,hc⟩ := hs.topology
  have : CompactSpace (realLevi s E) := isCompact_iff_compactSpace.mp
    (levi_closed hE hc).isCompact
  obtain ⟨R,hR,hr⟩ := compact_mean (inclusion hl)
  refine ⟨R,hR,fun f hf ↦ polynomial_of_compact hs _ (grading_real hE)
    (average_regular R hs hf) ?_⟩
  intro g k hk he
  let h : realLevi s E := ⟨⟨k,hk⟩,(fixes_iff_levi hE s k).mp he⟩
  have ht : Continuous (fun u : realLevi s E ↦ f (g * (inclusion hl u).val)) :=
    (regular_left hc hs hf g).comp continuous_subtypeVal
  have hu := hr (fun x ↦ f (g*x.val)) ht h
  change R (fun x ↦ f (g*(k*x.val))) = _ at hu
  simp only [averaged,mul_assoc]
  exact hu

end BMSZ.Theory.LeviExtension.CompactBase
