import CombUnipotent.Cartans.RealMatrixEigenCoordinates

/-! # Unitary isometries of classical spaces transport real groups and Cartan involutions -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module ℂ V] [Module ℂ W] [Module ℂ U]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {E : ClassicalSpace U}

structure Isometry (C : ClassicalSpace V) (D : ClassicalSpace W) where
  map : V ≃ₗ[ℂ] W
  B : ∀ x y, D.B (map x) (map y) = C.B x y
  J : ∀ x, map (C.J x) = D.J (map x)
  h : ∀ x y, D.h (map x) (map y) = C.h x y

namespace Isometry
variable (P : Isometry C D)

theorem L (x : V) : P.map (C.L x) = D.L (P.map x) := by
  apply sub_eq_zero.mp
  apply D.nondegenerate.1
  intro y
  obtain ⟨v,rfl⟩ := (P.map.surjective.comp C.J_surjective) y
  change D.B _ (P.map (C.J v)) = 0
  rw [map_sub,LinearMap.sub_apply,P.B,P.J,sub_eq_zero]
  exact (P.h x v).symm

def trans (Q : Isometry D E) : Isometry C E where
  map := P.map.trans Q.map
  B x y := (Q.B _ _).trans (P.B x y)
  J x := by rw [LinearEquiv.trans_apply,P.J,Q.J]; rfl
  h x y := (Q.h _ _).trans (P.h x y)

def symm : Isometry D C where
  map := P.map.symm
  B x y := by rw [← P.B,P.map.apply_symm_apply,P.map.apply_symm_apply]
  J x := by apply P.map.injective; rw [P.map.apply_symm_apply,P.J,P.map.apply_symm_apply]
  h x y := by rw [← P.h,P.map.apply_symm_apply,P.map.apply_symm_apply]

def transfer (g : V ≃ₗ[ℂ] V) : W ≃ₗ[ℂ] W := P.map.symm.trans (g.trans P.map)

theorem transfer_apply (g : V ≃ₗ[ℂ] V) (y : W) :
    P.transfer g y = P.map (g (P.map.symm y)) := rfl

theorem transfer_map (g : V ≃ₗ[ℂ] V) (x : V) :
    P.transfer g (P.map x) = P.map (g x) := by rw [transfer_apply,P.map.symm_apply_apply]

theorem transfer_det (g : V ≃ₗ[ℂ] V) :
    LinearMap.det (P.transfer g).toLinearMap = LinearMap.det g.toLinearMap :=
  LinearMap.det_conj g.toLinearMap P.map

theorem transfer_real {g : V ≃ₗ[ℂ] V} (hg : g ∈ C.realGroup) :
    P.transfer g ∈ D.realGroup := by
  have hb : ∀ x y, C.B (g x) (g y) = C.B x y := hg.1
  have hj : ∀ x, C.J (g x) = g (C.J x) := hg.2
  constructor
  · intro y z
    obtain ⟨u,rfl⟩ := P.map.surjective y
    obtain ⟨v,rfl⟩ := P.map.surjective z
    rw [transfer_map,transfer_map,P.B,P.B,hb]
  · intro y
    obtain ⟨x,rfl⟩ := P.map.surjective y
    rw [transfer_map,← P.J,hj,← P.J x,transfer_map]

end Isometry

end BMSZ.Counting.RealMatrix.Regular
