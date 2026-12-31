import CombUnipotent.AC.ReesPartsAction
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

/-- Compact finiteness on a summand agrees with compact finiteness of its underlying vector. -/
theorem central_part_finite_iff (b : Bool) (x : ↥(centralPart π b)) : FiniteOrbit A.native.K.subtype (centralAction d π b) x ↔ FiniteOrbit A.native.K.subtype π x.val := by
  constructor
  · intro h
    let S := Submodule.span ℂ (Set.range fun k ↦ (centralAction d π b) (A.native.K.subtype k) x)
    let S' := Submodule.span ℂ (Set.range fun k ↦ π (A.native.K.subtype k) x.val)
    have : FiniteDimensional ℂ S := h
    have hgoal : FiniteDimensional ℂ S' := by
      apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range ((centralPart π b).subtype.comp S.subtype))
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      have hk : (centralAction d π b) (A.native.K.subtype k) x ∈ S := by
        apply Submodule.subset_span
        exact ⟨k, rfl⟩
      apply LinearMap.mem_range.mpr
      exact ⟨⟨(centralAction d π b) (A.native.K.subtype k) x, hk⟩, rfl⟩
    exact hgoal
  · intro h
    let S := Submodule.span ℂ (Set.range fun k ↦ (centralAction d π b) (A.native.K.subtype k) x)
    let S' := Submodule.span ℂ (Set.range fun k ↦ π (A.native.K.subtype k) x.val)
    have : FiniteDimensional ℂ S' := h
    have hS_le : S ≤ S'.comap (centralPart π b).subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change π (A.native.K.subtype k) x.val ∈ S'
      apply Submodule.subset_span
      exact ⟨k, rfl⟩
    have hFmem : ∀ y : ↥S, (((centralPart π b).subtype.comp S.subtype) y) ∈ S' := by
      intro y
      exact hS_le y.property
    let g : ↥S →ₗ[ℂ] ↥S' := (((centralPart π b).subtype.comp S.subtype).codRestrict S' hFmem)
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      first
      | exact congrArg Subtype.val hab
      | simpa [g] using congrArg Subtype.val hab
    first
    | exact FiniteDimensional.of_injective g hg
    | exact FiniteDimensional.of_injective hg
    | exact FiniteDimensional.of_injective (f := g) hg
    | exact Module.Finite.of_injective g hg
    | exact Module.Finite.of_injective hg
    | exact Module.Finite.of_injective (f := g) hg
    | exact LinearMap.finiteDimensional_of_injective g hg
    | exact LinearMap.finiteDimensional_of_injective hg
    | exact LinearMap.finiteDimensional_of_injective (f := g) hg
    | exact finiteDimensional_of_injective g hg

end BMSZ.Theory.LeviExtension
