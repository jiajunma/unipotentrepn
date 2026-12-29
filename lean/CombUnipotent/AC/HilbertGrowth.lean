import CombUnipotent.AC.SymbolGeneration

/-! # The full layer bound from linear projections on the trace support -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable [FiniteDimensional ℂ V]

theorem layer (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u)) :
    layerBound Q F := by
  obtain ⟨N,hN⟩ := hF.eventual
  let b := Module.finBasis ℂ Q.p
  choose l hl using fun i ↦ (b.coord i).exists_extend (p := Q.p)
  have hf := truncation_finite F hF.finite N
  let c := Module.finBasis ℂ (truncation F N)
  let w := (truncation F N).subtype ∘ c
  have hw : truncation F N ≤ Submodule.span ℂ (Set.range w) := by
    rw [show Set.range w = (truncation F N).subtype '' Set.range c from
      Set.range_comp _ _,← Submodule.map_span,c.span_eq,Submodule.map_top,
      Submodule.range_subtype]
  obtain ⟨C,hC⟩ := coded l w (restricted b l hl ha)
  refine ⟨C,fun n ↦ ?_⟩
  rw [← truncation_rank F hF.finite]
  exact hC n _ (generates l w b hl ha (N := N) (fun m hm ↦ (hN m hm).le) hw n)

/-- Issue 195, including zero and arbitrary redundant linear symbols. -/
theorem hilbert (s : Cover G Q) : HilbertBound s :=
  fun _ _ _ _ _ hF ha ↦ layer hF ha

end BMSZ.AC.Growth
