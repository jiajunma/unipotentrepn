import CombUnipotent.Cartans.RealMatrixIsometry
import CombUnipotent.Cartans.RealMatrixUnitary

/-! # A real isometry that diagonalizes the given Lie algebra element -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V I J : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] [Fintype J]
  {C : ClassicalSpace V} {D : FormData I} {E : FormData J} {X : End ℂ V}

structure Presentation (C : ClassicalSpace V) (X : End ℂ V) (D : FormData I) where
  iso : Isometry C D.space
  value : I → ℂ
  distinct : Function.Injective value
  diagonal : ∀ x, iso.map (X x) = scales value (iso.map x)

def Element.initial [FiniteDimensional ℂ V] (R : Element C) (he : C.ε = 1) (hd : C.d = 1) :
    Presentation C R.op (R.data he hd) where
  iso := ⟨R.coords,R.coords_B he hd,R.coords_J he hd,R.coords_h he hd⟩
  value i := i.val
  distinct := Subtype.val_injective
  diagonal x := by
    funext i
    exact (coord R.weights R.weights_eigen i x).trans (mul_comm _ _)

namespace Presentation
variable (P : Presentation C X D)

def change (A : Coordinates D E) (h : A.unitary) : Presentation C X E where
  iso := P.iso.trans ⟨A.linear,A.B,A.J,A.h h⟩
  value := P.value ∘ A.index
  distinct := P.distinct.comp A.index.injective
  diagonal x := by
    change A.linear (P.iso.map (X x)) = scales _ (A.linear (P.iso.map x))
    rw [P.diagonal]
    funext j
    simp [scales,A.linear_apply,mul_assoc]

theorem commutes (g : V ≃ₗ[ℂ] V) :
    Commute X g.toLinearMap ↔
      ∀ y, P.iso.transfer g (scales P.value y) = scales P.value (P.iso.transfer g y) := by
  constructor
  · intro hc y
    obtain ⟨x,rfl⟩ := P.iso.map.surjective y
    rw [← P.diagonal,P.iso.transfer_map,P.iso.transfer_map,← P.diagonal]
    exact congrArg P.iso.map (DFunLike.congr_fun hc.eq.symm x)
  · intro h
    apply LinearMap.ext
    intro x
    have hx := h (P.iso.map x)
    rw [← P.diagonal,P.iso.transfer_map,P.iso.transfer_map,← P.diagonal] at hx
    exact P.iso.map.injective hx.symm

variable [DecidableEq I]

theorem is_diagonal (g : V ≃ₗ[ℂ] V) (hc : Commute X g.toLinearMap) :
    ∃ z, ∀ x, P.iso.transfer g x = scales z x := by
  let T : Set (I → ℂ) := {P.value}
  have ht : separates T := fun i j h ↦ ⟨P.value,rfl,P.distinct.ne h⟩
  have hg : centralizes (P.iso.transfer g) T := by
    rintro _ (rfl : _ = P.value)
    exact (P.commutes g).mp hc
  obtain ⟨z,hz⟩ := Change.diagonal _ ht hg
  exact ⟨z,scale_of_diagonal _ hz⟩
end Presentation

end BMSZ.Counting.RealMatrix.Regular
