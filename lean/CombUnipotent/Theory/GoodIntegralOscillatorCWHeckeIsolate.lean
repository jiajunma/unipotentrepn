import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeDiagonal

/-! # Isolating one simple module by Jacobson density -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Module A (V i)] [∀ i, IsSimpleModule A (V i)]
  [∀ i, IsScalarTower ℂ A (V i)]

variable (h : Distinguished A V)
include h

/-- Jacobson density produces an actual projection since the product
is finite dimensional. -/
theorem central_projection (j : ι) :
    ∃ a : A, ∀ x : ∀ i, V i, a • x = Pi.single j (x j) := by
  let W := ∀ i, V i
  let p : Module.End (Module.End A W) W :=
    { toFun := fun x ↦ Pi.single j (x j)
      map_add' := fun x y ↦ map_add (LinearMap.single A V j) (x j) (y j)
      map_smul' := fun f x ↦ projection_commutes h f x j }
  have : Module.Finite (Module.End A W) W := .of_restrictScalars_finite ℂ _ _
  obtain ⟨a,ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) p
  exact ⟨a,fun x ↦ DFunLike.congr_fun ha x⟩

theorem isolate (j : ι) :
    ∃ a : A, (∀ x : V j, a • x = x) ∧ ∀ i, i ≠ j → ∀ x : V i, a • x = 0 := by
  obtain ⟨a,ha⟩ := central_projection h j
  refine ⟨a,fun x ↦ ?_,fun i hi x ↦ ?_⟩
  · have he := congrFun (ha (Pi.single j x)) j
    simpa only [Pi.smul_apply,Pi.single_eq_same] using he
  have he := congrFun (ha (Pi.single i x)) i
  simpa only [Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_of_ne hi] using he

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
