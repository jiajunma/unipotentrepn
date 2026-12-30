import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.Complex.Basic

/-! # Viewing a finite coordinate module over a polynomial presentation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


variable {P B Z : Type} [CommRing P] [CommRing B] [Algebra ℂ P] [Algebra ℂ B]
  [AddCommGroup Z] [Module B Z] (φ : P →ₐ[ℂ] B)

theorem pullback_finite (h : Function.Surjective φ) (hf : Module.Finite B Z) :
    letI := Module.compHom Z φ.toRingHom
    Module.Finite P Z := by
  let : Algebra P B := φ.toRingHom.toAlgebra
  let := Module.compHom Z φ.toRingHom
  have : IsScalarTower P B Z := ⟨fun p b z ↦ mul_smul (φ p) b z⟩
  exact .of_fg_top (hf.fg_top.restrictScalars_of_surjective (R := P) h)

theorem pullback_tower (Z : Type) [AddCommGroup Z] [Module B Z] [Module ℂ Z]
    [IsScalarTower ℂ B Z] :
    letI := Module.compHom Z φ.toRingHom
    IsScalarTower ℂ P Z := by
  let := Module.compHom Z φ.toRingHom
  refine ⟨fun c p z ↦ ?_⟩
  change φ (c • p) • z = c • (φ p • z)
  rw [map_smul,smul_assoc]

end BMSZ.Theory.LeviExtension.Effective
