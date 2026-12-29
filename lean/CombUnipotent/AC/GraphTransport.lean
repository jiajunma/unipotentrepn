import CombUnipotent.AC.GraphRelations
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Flat.Basic

/-! # The first graph relations under flat scalar extension -/

noncomputable section

namespace BMSZ.AC.Graph
open TensorProduct
open scoped TensorProduct Classical

variable {k R A U V ι : Type} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module A V]
  (d : ι → Module.End R U) (D : ι → Module.End A V)
  (e : A ⊗[R] U ≃ₗ[A] V)

/-- Extend a coordinate equivalence to the direct sum, for any index set. -/
def family (J : Type) : A ⊗[R] (J →₀ U) ≃ₗ[A] (J →₀ V) :=
  finsuppRight R A A U J ≪≫ₗ Finsupp.mapRange.linearEquiv e

theorem family_single {J : Type} (a : A) (j : J) (u : U) :
    family e J (a ⊗ₜ[R] Finsupp.single j u) = Finsupp.single j (e (a ⊗ₜ[R] u)) := by
  rw [family,LinearEquiv.trans_apply,finsuppRight_tmul_single,
    Finsupp.mapRange.linearEquiv_apply,Finsupp.mapRange_single]

variable (he : ∀ i a u, D i (e (a ⊗ₜ[R] u)) = e (a ⊗ₜ[R] d i u))

include he

theorem first_transport :
    (first D).comp (family e ι).toLinearMap =
      e.toLinearMap.comp (AlgebraTensorModule.lTensor A A (first d)) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | tmul a v =>
    induction v using Finsupp.induction_linear with
    | zero => rw [tmul_zero,map_zero,map_zero]
    | add _ _ ha hb => rw [tmul_add,map_add,map_add,ha,hb]
    | single i u =>
      rw [LinearMap.comp_apply,LinearEquiv.coe_coe,family_single,first_single,he,
        LinearMap.comp_apply,AlgebraTensorModule.lTensor_tmul,first_single]
      rfl

theorem second_transport :
    (second D).comp (family e (ι × ι)).toLinearMap =
      (family e ι).toLinearMap.comp (AlgebraTensorModule.lTensor A A (second d)) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | tmul a v =>
    induction v using Finsupp.induction_linear with
    | zero => rw [tmul_zero,map_zero,map_zero]
    | add _ _ ha hb => rw [tmul_add,map_add,map_add,ha,hb]
    | single ij u =>
      obtain ⟨i,j⟩ := ij
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,family_single,second_single,he,
        AlgebraTensorModule.lTensor_tmul,tmul_sub,map_sub]

theorem flat_transport [Module.Flat R A] (h : Function.Exact (second d) (first d)) :
    Function.Exact (second D) (first D) :=
  Function.Exact.of_ladder_linearEquiv_of_exact
    (second_transport d D e he) (first_transport d D e he)
    (Module.Flat.lTensor_exact A h)

end BMSZ.AC.Graph
