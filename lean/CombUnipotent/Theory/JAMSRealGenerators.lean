import CombUnipotent.Theory.JAMSExtendedLie

/-! # Complex enveloping actions and their real generators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem real_generator_ext {f : Family} {n : ℕ} {R : Type} [LieRing R] {V : Type} [AddCommGroup V]
    [Module ℂ V] (i : R →+ f.Lie n) (hi : Function.Bijective (pairExpansion i)) {D E : f.U n →ₐ[ℂ]
    Module.End ℂ V} (he : ∀ x, D (ι ℂ (i x)) = E (ι ℂ (i x))) :
    D = E := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun z ↦ ?_
  change D (ι ℂ z) = E (ι ℂ z)
  obtain ⟨⟨x, y⟩, hp⟩ := hi.surjective z
  rw [← hp]
  change D (ι ℂ (i x + Complex.I • i y)) =
    E (ι ℂ (i x + Complex.I • i y))
  simp only [map_add, map_smul, he]

end BMSZ.Theory.Paper.JAMS.Family
