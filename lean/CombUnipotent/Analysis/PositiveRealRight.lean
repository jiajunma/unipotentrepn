import CombUnipotent.Analysis.PositiveRealDual

/-!
# The right radical quotient and its target representation

The inverse on the left quotient determines the right action through
the nondegenerate reduced pairing. The induced conjugate map intertwines
the two actions.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Target
open MeasureTheory CompletedTensor

variable {H G : Type*} [Group H] [MeasurableSpace G]
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {dg : Measure G} {C : ℝ}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  (T : Target H B) (I : MatrixIntegral dg A B p q C)

theorem right_adjoint (h : H) :
    Pairing.Adjoint I.form.flip
      (CompletedTensor.map (ContinuousLinearMap.id ℂ U) (T.dual h)).toLinearMap
      (T.onTensor E h⁻¹).toLinearMap := by
  intro x y
  simp only [LinearMap.flip_apply]
  simpa only [inv_inv] using (T.adjoint I h⁻¹ y x).symm

def rightOp (h : H) :
    (CompletedTensor U V ⧸ I.form.flip.ker) →L[ℂ] (CompletedTensor U V ⧸ I.form.flip.ker) :=
  ⟨(T.right_adjoint I h).action,(T.right_adjoint I h).continuous_action
    (CompletedTensor.map (ContinuousLinearMap.id ℂ U) (T.dual h)).continuous⟩

theorem reduced_adjoint (h : H) (x y) :
    I.form.reduce x (T.rightOp I h y) = I.form.reduce (T.onQuotient I h⁻¹ x) y := by
  obtain ⟨x,rfl⟩ := I.form.ker.mkQ_surjective x
  obtain ⟨y,rfl⟩ := I.form.flip.ker.mkQ_surjective y
  exact T.right_adjoint I h y x

omit [IsTopologicalAddGroup F] in
private theorem right_ext {x y : CompletedTensor U V ⧸ I.form.flip.ker}
    (h : ∀ z, I.form.reduce z x = I.form.reduce z y) : x = y := by
  apply sub_eq_zero.mp
  apply Pairing.reduce_right
  intro z
  rw [map_sub,h,sub_self]

/-- The group laws follow downstairs, even if the given dual operators
are only specified by their effect on matrix coefficients. -/
def onRight :
    H →* ((CompletedTensor U V ⧸ I.form.flip.ker) →L[ℂ] (CompletedTensor U V ⧸ I.form.flip.ker)) where
  toFun := T.rightOp I
  map_one' := by
    ext y
    change T.rightOp I 1 y = y
    apply right_ext I
    intro z
    rw [T.reduced_adjoint,inv_one,map_one]
    rfl
  map_mul' h k := by
    ext y
    change T.rightOp I (h*k) y = T.rightOp I h (T.rightOp I k y)
    apply right_ext I
    intro z
    rw [T.reduced_adjoint,T.reduced_adjoint,T.reduced_adjoint,mul_inv_rev,map_mul]
    rfl

@[simp] theorem onRight_mk (h : H) (y) :
    T.onRight I h (I.form.flip.ker.mkQ y) =
      I.form.flip.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ U) (T.dual h) y) := rfl

theorem reduced_invariant (h : H) (x y) :
    I.form.reduce (T.onQuotient I h x) (T.onRight I h y) = I.form.reduce x y := by
  obtain ⟨x,rfl⟩ := I.form.ker.mkQ_surjective x
  obtain ⟨y,rfl⟩ := I.form.flip.ker.mkQ_surjective y
  exact T.invariant I h x y

theorem conjugate_equivariant [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]
    (J : E →L⋆[ℂ] U) (L : F →L⋆[ℂ] V) (hJ : DenseRange J) (hL : DenseRange L)
    (hp : ∀ x, Nonnegative (realize I.form (conjMap J L) x x))
    (he : ∀ h y, L (T.act h y) = T.dual h (L y)) (h : H) (x) :
    let j := quotientConj I.continuous_form (conjMap_dense J L hJ hL) hp
    j (T.onQuotient I h x) = T.onRight I h (j x) := by
  obtain ⟨x,rfl⟩ := I.form.ker.mkQ_surjective x
  exact congrArg I.form.flip.ker.mkQ (conjMap_intertwine J L _ _ (he h) x)

end BMSZ.Analysis.Positive.Target
