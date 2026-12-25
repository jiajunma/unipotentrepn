import CombUnipotent.Orbit.Hermitian
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # A Hermitian form as a self-adjoint operator for a chosen metric -/

noncomputable section

namespace BMSZ.Orbit.Hermitian
open Module LinearMap
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {Q : Hermitian V} {A : Module.End ℂ V} {J : V →ₗ⋆[ℂ] V} {d : ℂ}

/-- Our forms are linear in the first argument, whereas the mathlib
inner product is linear in the second. -/
def Represents (Q : Hermitian V) (A : Module.End ℂ V) : Prop :=
  ∀ x y, ⟪y,A x⟫_ℂ = Q.B x y

theorem represent [FiniteDimensional ℂ V] (Q : Hermitian V) :
    ∃ A, Q.Represents A := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let R (x : V) := (InnerProductSpace.toDual ℂ V).symm
    (LinearMap.toContinuousLinearMap (Q.left x))
  have hl (x y : V) : ⟪R x,y⟫_ℂ = Q.B y x := InnerProductSpace.toDual_symm_apply
  have hr (x y : V) : ⟪y,R x⟫_ℂ = Q.B x y := by
    rw [← inner_conj_symm,hl,Q.herm]
  let A : Module.End ℂ V := {
    toFun := R
    map_add' := fun x y ↦ ext_inner_left ℂ fun z ↦ by rw [hr,Q.add,inner_add_right,hr,hr]
    map_smul' := fun a x ↦ ext_inner_left ℂ fun z ↦ by
      rw [hr,Q.smul,RingHom.id_apply,inner_smul_right,hr] }
  exact ⟨A,hr⟩

namespace Represents

theorem symmetric (h : Q.Represents A) : A.IsSymmetric := by
  intro x y
  rw [← inner_conj_symm,h,h,Q.herm]

theorem injective (h : Q.Represents A) (hn : ∀ x, (∀ y, Q.B x y = 0) → x = 0) :
    Function.Injective A := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact hn x fun y ↦ by rw [← h,hx,inner_zero_right]

theorem commute (h : Q.Represents A) (hj : Function.Surjective J)
    (hi : ∀ x y, ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ)
    (hq : ∀ x y, Q.B (J x) (J y) = d * conj (Q.B x y)) (x : V) :
    A (J x) = d • J (A x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨y,rfl⟩ := hj y
  rw [h,hq,inner_smul_right,hi,h]

end Represents
end BMSZ.Orbit.Hermitian
