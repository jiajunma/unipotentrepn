import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Orbit.OperatorRoot
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Polynomial correction of a linear identification for both symmetry signs -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Orbit Module

theorem form_ratio_exists {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B Q :
    LinearMap.BilinForm ℂ V) (h : B.Nondegenerate) :
    ∃ A : Module.End ℂ V, ∀ x y, B (A x) y = Q x y := by
  refine ⟨(B.toDual h).symm.toLinearMap.comp Q, ?_⟩
  intro x y
  exact congrArg (fun g : Module.Dual ℂ V ↦ g y) ((B.toDual h).apply_symm_apply (Q x))

theorem form_ratio_injective {V : Type} [AddCommGroup V] [Module ℂ V] {B Q : LinearMap.BilinForm ℂ
    V} {A : Module.End ℂ V} (hr : ∀ x y, B (A x) y = Q x y) (hq : Q.Nondegenerate) :
    Function.Injective A := by
  apply (injective_iff_map_eq_zero A).mpr
  intro x hx
  apply hq.1
  intro y
  rw [← hr x y, hx]
  simp

theorem form_ratio_adjoint {V : Type} [AddCommGroup V] [Module ℂ V] {B Q : LinearMap.BilinForm ℂ V}
    {A : Module.End ℂ V} (hr : ∀ x y, B (A x) y = Q x y) {ε : ℂ} (hb : ∀ x y, B y x = ε * B x y)
    (hq : ∀ x y, Q y x = ε * Q x y) :
    ∀ x y, B (A x) y = B x (A y) := by
  intro x y
  rw [hr x y, hb (A y) x, hr y x, ← hq y x]

theorem form_ratio_sqrt {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {B :
    LinearMap.BilinForm ℂ V} {A : Module.End ℂ V} (hi : Function.Injective A) (ha : ∀ x y, B (A x)
    y = B x (A y)) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ x y, B (e x) (e y) = B (A x) y := by
  obtain ⟨q, hq⟩ := SquareRoot.invertible hi
  let F : Module.End ℂ V := Polynomial.aeval A q
  have hs : F * F = A := hq
  have hF : Function.Injective F := by
    intro x y hxy
    apply hi
    rw [← hs]
    simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply] using
      congrArg (fun z => F z) hxy
  refine ⟨LinearEquiv.ofInjectiveEndo F hF, ?_⟩
  intro x y
  change B (F x) (F y) = B (A x) y
  rw [← SquareRoot.eval_adjoint ha q (F x) y]
  change B ((F * F) x) y = B (A x) y
  rw [hs]

end BMSZ.Theory.Paper.JAMS.Family
