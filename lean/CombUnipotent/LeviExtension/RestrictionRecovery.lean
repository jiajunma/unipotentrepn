import CombUnipotent.LeviExtension.RestrictionSeparation

/-! # Exact polynomial extension from the compact group to the complex cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct


open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit MeasureTheory

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} [TopologicalSpace s.realCompact]
  [FiniteDimensional ℂ V] (hc : CompactCoordinates s)
  [IsTopologicalGroup s.realCompact] [CompactSpace s.realCompact]

omit [IsTopologicalGroup s.realCompact] in
theorem extend_entries (i : V × V ⊕ Bool) :
    ∃ b ∈ CoverRing.ring s, ∀ k : s.realCompact, b k.val = separating hc i k := by
  rcases i with i|b
  · exact ⟨_,matrix_regular (pair_matrix s i),fun _ ↦ rfl⟩
  · cases b
    · exact ⟨_,(CoverRing.coord s (.inr false)).prop,fun k ↦ (vacuum_star hc k).symm⟩
    · exact ⟨_,(CoverRing.coord s (.inr true)).prop,fun _ ↦ rfl⟩

omit [IsTopologicalGroup s.realCompact] in
theorem extend_separating (u : C(s.realCompact,ℂ)) (hu : u ∈ polynomials (separating hc)) :
    ∃ b ∈ CoverRing.ring s, ∀ k : s.realCompact, b k.val = u k := by
  induction hu using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact extend_entries hc i
  | algebraMap r => exact ⟨_,(CoverRing.ring s).algebraMap_mem r,fun _ ↦ rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    exact ⟨_,(CoverRing.ring s).add_mem ha hb,fun k ↦ congrArg₂ (· + ·) (ea k) (eb k)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    exact ⟨_,(CoverRing.ring s).mul_mem ha hb,fun k ↦ congrArg₂ (· * ·) (ea k) (eb k)⟩

include hc in
theorem extend_finite [T2Space s.realCompact] [SecondCountableTopology s.realCompact]
    (hs : ClassicalCover s) (u : C(s.realCompact,ℂ))
    (hu : FiniteDimensional ℂ (Howe.orbit (left s.realCompact) u)) :
    ∃ b ∈ CoverRing.ring s, ∀ k : s.realCompact, b k.val = u k := by
  let := borel s.realCompact
  have : BorelSpace s.realCompact := ⟨rfl⟩
  let μ := Measure.haar (G := s.realCompact)
  have := Analysis.SectionTen.InductionStep.compact_right μ
  exact extend_separating hc u (recover μ (separating hc) (separates_star hc)
    (separates_left hc) (separates_finite hc) u hu
    (fun x y h ↦ congrArg u (separates_cover hc hs x y h)))

end BMSZ.Theory.LeviExtension.CompactBase
