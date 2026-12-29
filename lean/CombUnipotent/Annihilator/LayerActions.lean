import CombUnipotent.Annihilator.LayerOperators

/-! # The two actions on a layer of the simultaneous operator algebra
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
  {X : HCModule S} {N : Fibre S.PairAlgebra} {U V : Submodule ℂ X.joint.V}
  (f : Factor X.joint N U V)

/-- The algebra relations descend because the domain is stable
and the map onto the factor is surjective. -/
def layerAlgebra : D.U →ₐ[ℂ] Module.End ℂ N.V where
  toFun a := N.d (FreeAlgebra.ι ℂ (Sum.inl a))
  map_zero' := by
    rw [← map_zero N.d]
    apply operator_eq f
    rw [map_zero X.joint.d, X.joint_left]
    exact map_zero X.M.d
  map_one' := by
    rw [← map_one N.d]
    apply operator_eq f
    rw [map_one X.joint.d, X.joint_left]
    exact map_one X.M.d
  map_add' a b := by
    rw [← map_add N.d]
    apply operator_eq f
    rw [map_add X.joint.d, X.joint_left, X.joint_left, X.joint_left]
    exact map_add X.M.d a b
  map_mul' a b := by
    rw [← map_mul N.d]
    apply operator_eq f
    rw [map_mul X.joint.d, X.joint_left, X.joint_left, X.joint_left]
    exact map_mul X.M.d a b
  commutes' z := by
    rw [← N.d.commutes z]
    apply operator_eq f
    rw [X.joint.d.commutes, X.joint_left]
    exact X.M.d.commutes z

def layerCompact : Representation ℂ S.K.G N.V where
  toFun k := N.d (FreeAlgebra.ι ℂ (Sum.inr k))
  map_one' := by
    rw [← map_one N.d]
    apply operator_eq f
    rw [map_one X.joint.d, X.joint_right]
    exact map_one X.action
  map_mul' k j := by
    rw [← map_mul N.d]
    apply operator_eq f
    rw [map_mul X.joint.d, X.joint_right, X.joint_right, X.joint_right]
    exact map_mul X.action k j

theorem layer_compatible (k : S.K.G) (a : D.U) (v : N.V) :
    layerCompact f k (layerAlgebra f a v) =
      layerAlgebra f (F.twist (S.includeK.hom k) a) (layerCompact f k v) := by
  let l (r : D.U) : S.PairAlgebra := FreeAlgebra.ι ℂ (Sum.inl r)
  let g : S.PairAlgebra := FreeAlgebra.ι ℂ (Sum.inr k)
  have he : X.joint.d (g * l a) = X.joint.d (l (F.twist (S.includeK.hom k) a) * g) := by
    dsimp only [g, l]
    rw [map_mul, map_mul, X.joint_right, X.joint_left, X.joint_left]
    exact LinearMap.ext (X.compatible k a)
  have ht := operator_eq f he
  rw [map_mul, map_mul] at ht
  exact LinearMap.congr_fun ht v

end BMSZ.Counting.Continuation.AV.Composition
