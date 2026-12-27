import CombUnipotent.Analysis.QuotientDualTarget
import CombUnipotent.Analysis.DoubleAmbient

/-! # The ambient lift of the trivial representation in (7.7) -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory

variable {H G F V : Type*} [Group H] [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {B : H × G → Pairing F V} {e : H} {R : Move B e} {D : Pairing F V}

/-- The ambient action need not split as a tensor product. -/
structure Ambient (R : Move B e) (D : Pairing F V) (dg : Measure G) : Prop where
  laws : R.Laws
  cont : Continuous (fun p : F × V ↦ D p.1 p.2)
  formula : ∀ x y, D x y = ∫ g, B (e,g) x y ∂dg

namespace Ambient
variable (X : Ambient R D dg)

omit [IsTopologicalAddGroup F] [IsTopologicalAddGroup V] in
include X in
theorem adjoint (k : H) : Pairing.Adjoint D (R.left k).toLinearMap (R.right k).toLinearMap := by
  intro x y
  rw [X.formula,X.formula]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦
    (R.first k g x y).symm.trans (R.second k g x y))

def left : H →* ((F ⧸ D.ker) →L[ℂ] (F ⧸ D.ker)) where
  toFun k := ⟨(X.adjoint k).action,(X.adjoint k).continuous_action (R.left k).continuous⟩
  map_one' := by
    ext x
    obtain ⟨x,rfl⟩ := D.ker.mkQ_surjective x
    exact congrArg D.ker.mkQ (X.laws.one x)
  map_mul' k l := by
    ext x
    obtain ⟨x,rfl⟩ := D.ker.mkQ_surjective x
    exact congrArg D.ker.mkQ (X.laws.mul k l x)

omit [IsTopologicalAddGroup V] in
@[simp] theorem left_mk (g x) : X.left g (D.ker.mkQ x) = D.ker.mkQ (R.left g x) := rfl

omit [IsTopologicalAddGroup F] [IsTopologicalAddGroup V] in
include X in
theorem flip_adjoint (k : H) :
    Pairing.Adjoint D.flip (R.right k⁻¹).toLinearMap (R.left k⁻¹).toLinearMap :=
  fun y x ↦ (X.adjoint k⁻¹ x y).symm

def rightOp (g : H) : (V ⧸ D.flip.ker) →L[ℂ] (V ⧸ D.flip.ker) :=
  ⟨(X.flip_adjoint g).action,(X.flip_adjoint g).continuous_action (R.right g⁻¹).continuous⟩

theorem pairedOp : Paired X.left X.rightOp (Pairing.reduce D) := by
  refine ⟨Pairing.continuous_reduce X.cont,Pairing.reduce_left _,Pairing.reduce_right _,?_⟩
  intro g x y
  obtain ⟨x,rfl⟩ := D.ker.mkQ_surjective x
  obtain ⟨y,rfl⟩ := D.flip.ker.mkQ_surjective y
  exact X.flip_adjoint g y x

def right : H →* ((V ⧸ D.flip.ker) →L[ℂ] (V ⧸ D.flip.ker)) where
  toFun := X.rightOp
  map_one' := by
    ext y
    apply X.pairedOp.ext
    intro x
    change Pairing.reduce D x (X.rightOp 1 y) = Pairing.reduce D x y
    rw [X.pairedOp.adjoint,inv_one,map_one]
    rfl
  map_mul' k l := by
    ext y
    apply X.pairedOp.ext
    intro x
    change Pairing.reduce D x (X.rightOp (k*l) y) =
      Pairing.reduce D x (X.rightOp k (X.rightOp l y))
    rw [X.pairedOp.adjoint,X.pairedOp.adjoint,X.pairedOp.adjoint,mul_inv_rev,map_mul]
    rfl

theorem paired : Paired X.left X.right (Pairing.reduce D) := X.pairedOp

omit [IsTopologicalAddGroup V] in
theorem coefficient (k x y) :
    Pairing.reduce D (X.left k (D.ker.mkQ x)) (D.flip.ker.mkQ y) =
    ∫ g, B (k,g) x y ∂dg := by
  rw [X.left_mk,Pairing.reduce_mk,X.formula]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ (R.first k g x y).symm)

end Ambient
end BMSZ.Analysis.QuotientDual
