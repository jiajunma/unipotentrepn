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

theorem real_action_exists {f : Family} {n : ℕ} {R : Type} [LieRing R] [LieAlgebra ℝ R] {V : Type}
    [AddCommGroup V] [Module ℂ V] (i : R →+ f.Lie n) (hi : Function.Bijective (pairExpansion i))
    (his : ∀ (a : ℝ) (x : R), i (a • x) = (a : ℂ) • i x) (hib : ∀ x y : R, i ⁅x,y⁆ = ⁅i x,i y⁆) (d
    : R →ₗ⁅ℝ⁆ Module.End ℂ V) :
    ∃ D : f.U n →ₐ[ℂ] Module.End ℂ V, ∀ x, D (ι ℂ (i x)) = d x := by
  let e := d.toLinearMap.toAddMonoidHom
  have hes : ∀ (a : ℝ) (x : R), e (a • x) = (a : ℂ) • e x := by
    intro a x
    change d (a • x) = (a : ℂ) • d x
    exact (map_smul d a x).trans (IsScalarTower.algebraMap_smul ℂ a (d x)).symm
  have heb : ∀ x y : R, e ⁅x, y⁆ = ⁅e x, e y⁆ := by
    intro x y
    exact LieHom.map_lie d x y
  let H := extendedLie i e hi his hes hib heb
  refine ⟨UniversalEnvelopingAlgebra.lift ℂ H, fun x ↦ ?_⟩
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  exact pair_extension_real i e hi x

end BMSZ.Theory.Paper.JAMS.Family
