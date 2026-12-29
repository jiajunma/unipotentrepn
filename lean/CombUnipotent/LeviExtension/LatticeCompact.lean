import CombUnipotent.LeviExtension.LatticeTests
import CombUnipotent.LeviExtension.LatticeSpan
import CombUnipotent.LeviExtension.LatticeBlocks

/-! # Finite compact multiplicities of the auxiliary fibre and separation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open MeasureTheory Orbits Analysis.SectionTen.Moment.Fock
open Analysis.SectionTen.HarishChandra Analysis.QuotientDual

namespace ParameterLattice

variable {L : ParameterLattice M} {R : Type} [CommRing R] [Algebra ℂ R] [Module R X]
  [IsScalarTower ℂ R X] (C : L.ConstantSections R)
  [FiniteDimensional ℂ V] [TopologicalSpace s.realCompact] [IsTopologicalGroup s.realCompact]
  [CompactSpace s.realCompact] [MeasurableSpace s.realCompact] [BorelSpace s.realCompact]
  (dk : Measure s.realCompact) [IsProbabilityMeasure dk] (hc : CompactCoordinates s)
  {κ : s.realCompact → ℂ} (hk : Continuous κ)

variable (D : L.Axis R) (hs : ClassicalCover s) (hi : FiniteTypes L.fibre.K)
  [dk.IsMulRightInvariant] [dk.IsInvInvariant] [dk.IsOpenPosMeasure]

include C D hs hi dk hc in
theorem auxiliary_tests [IsNoetherianRing R] : FiniteTypes L.auxiliary.K := by
  intro Y _ _ _ τ
  obtain ⟨f,hf,ht,he⟩ := return_test dk hc L τ
  obtain ⟨U,hu,hb⟩ := weighted_block C dk hc hf hs hi ht
  obtain ⟨q,hq⟩ := Axis.extension (L := L)
  obtain ⟨S,hS,h⟩ := D.image_finite hq U hu
  refine ⟨S,hS,fun F hF v ↦ ?_⟩
  obtain ⟨a,ha⟩ := L.restricted.range.mkQ_surjective (F v)
  rw [← he q hq F hF v a ha]
  exact h _ (weighted_stable dk hc hf L _ a.prop) (hb _)

include C D hs hi dk hc in
theorem pieces_from_sections (full : ∀ x, ∃ n : ℕ, (L.z ^ n) x ∈ L.A) :
    L.Pieces := by
  apply L.pieces_of_blocks D.closed D.parameter
  intro x
  obtain ⟨f,hf,ht,he⟩ := return_vector (M := M) dk hc x
  obtain ⟨U,hu,hb⟩ := weighted_block C dk hc hf hs hi ht
  exact ⟨_,U,he,weighted_commutes dk hc hf L,weighted_stable dk hc hf L,hb,hu,fun x _ ↦ full x⟩

end ParameterLattice
end BMSZ.Theory.LeviExtension
