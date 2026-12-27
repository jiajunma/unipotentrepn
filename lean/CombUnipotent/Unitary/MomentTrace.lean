import CombUnipotent.Unitary.Contraction

/-! # Both moment coordinates have the same sign for the ordinary tensor action -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

open scoped TensorProduct
namespace Moment
variable (Q R)

/-- A polarized trace formula for the action on the first factor. -/
theorem trace_left [FiniteDimensional ℂ V] (D : Module.End ℂ V)
    (z t : V ⊗[ℂ] W) :
    (product Q R).B (TensorProduct.map D LinearMap.id z) t =
      trace ℂ V (D.comp ((left R z).comp (right Q t))) := by
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    let l : V →ₗ[ℂ] ℂ :=
      ⟨⟨fun x ↦ Q.B x (left R t w),fun _ _ ↦ Q.add _ _ _⟩,fun _ _ ↦ Q.smul _ _ _⟩
    have he : D.comp ((left R (v ⊗ₜ[ℂ] w)).comp (right Q t)) = l.smulRight (D v) := by
      ext x
      rw [comp_apply,comp_apply,left_pure,map_smul,smulRight_apply]
      change _ = Q.B x (left R t w) • _
      rw [← R.herm,← transpose,Q.herm]
    rw [he,trace_smulRight,TensorProduct.map_tmul,id_apply]
    exact evaluate_pure Q R t _ _
  | add a b ha hb =>
    rw [map_add,Hermitian.add,ha,hb,map_add,add_comp,comp_add,map_add]

theorem flip (s t : V ⊗[ℂ] W) :
    (product R Q).B (TensorProduct.comm ℂ V W s) (TensorProduct.comm ℂ V W t) =
      (product Q R).B s t := by
  induction s using TensorProduct.inductionOn with
  | tmul v w =>
    induction t using TensorProduct.inductionOn with
    | tmul x y => simp [product_pure,mul_comm]
    | add a b ha hb => rw [map_add,Hermitian.add_right,Hermitian.add_right,ha,hb]
  | add a b ha hb => rw [map_add,Hermitian.add,Hermitian.add,ha,hb]

theorem trace_right [FiniteDimensional ℂ W] (D : Module.End ℂ W)
    (z t : V ⊗[ℂ] W) :
    (product Q R).B (TensorProduct.map LinearMap.id D z) t =
      trace ℂ W (D.comp ((right Q z).comp (left R t))) := by
  have he : TensorProduct.comm ℂ V W (TensorProduct.map LinearMap.id D z) =
      TensorProduct.map D LinearMap.id (TensorProduct.comm ℂ V W z) := by
    induction z using TensorProduct.inductionOn with
    | tmul v w => simp
    | add a b ha hb => simp only [map_add,ha,hb]
  rw [← flip Q R,he,trace_left]
  have hr : right R (TensorProduct.comm ℂ V W t) = left R t := by
    simp [right]
  rw [hr]
  rfl

/-- Taking the imaginary part gives the two coordinates of the real
symplectic moment map, up to the same normalization on both factors. -/
theorem trace_action [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (D : Module.End ℂ V) (E : Module.End ℂ W) (z : V ⊗[ℂ] W) :
    (product Q R).B
      (TensorProduct.map D LinearMap.id z + TensorProduct.map LinearMap.id E z) z =
      trace ℂ V (D.comp (top Q R z)) + trace ℂ W (E.comp (bottom Q R z)) := by
  rw [Hermitian.add,trace_left,trace_right]
  rfl

theorem trace_action_im [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (D : Module.End ℂ V) (E : Module.End ℂ W) (z : V ⊗[ℂ] W) :
    ((product Q R).B
      (TensorProduct.map D LinearMap.id z + TensorProduct.map LinearMap.id E z) z).im =
      (trace ℂ V (D.comp (top Q R z))).im + (trace ℂ W (E.comp (bottom Q R z))).im := by
  rw [trace_action,Complex.add_im]

end Moment

end BMSZ.TypeA.Induction
