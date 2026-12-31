import CombUnipotent.Analysis.NativeRallisDeckComplement
import CombUnipotent.Analysis.QuotientDualDescent

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep ClassicalGroup.RallisRange
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  (π : A.G →* (E →L[ℂ] E))

include d

/-- Both projections commute with passage to the compact-finite subspace. -/
theorem central_finite (x : E) (hx : FiniteOrbit A.native.K.subtype π x) :
    FiniteOrbit A.native.K.subtype π (Deck.projection π x) ∧
      FiniteOrbit A.native.K.subtype π (x - Deck.projection π x) := by
  constructor
  · exact QuotientDual.FiniteOrbit.map (T := Deck.projection π)
      (he := fun g u ↦ Deck.equivariant d π g u) (h := hx)
  · have he : ∀ (g : A.G) (u : E),
        ((1 : E →L[ℂ] E) - Deck.projection π) (π g u) =
          π g (((1 : E →L[ℂ] E) - Deck.projection π) u) := by
      intro g u
      change π g u - Deck.projection π (π g u) =
        π g (u - Deck.projection π u)
      rw [Deck.equivariant d π, map_sub]
    have h₂ : FiniteOrbit A.native.K.subtype π
        (((1 : E →L[ℂ] E) - Deck.projection π) x) :=
      QuotientDual.FiniteOrbit.map
        (T := (1 : E →L[ℂ] E) - Deck.projection π) (he := he) (h := hx)
    simpa using h₂

end BMSZ.Theory.LeviExtension
