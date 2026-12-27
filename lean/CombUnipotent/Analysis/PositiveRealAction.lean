import CombUnipotent.Analysis.PositiveRealSplit

/-!
# The target group on the actual integral quotient

Coefficient invariance on the oscillator alone yields the target action,
the quotient projection identity, and invariance of the integrated form.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {H G : Type*} [Group H]
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}

/-- Only the operator on the primal oscillator needs the action laws.
The operator on the second oscillator realizes the contragredient. -/
structure Target (H : Type*) [Group H] (B : G → Pairing F V) where
  act : H →* (F →L[ℂ] F)
  dual : H → V →L[ℂ] V
  covariant : ∀ h g y v, B g (act h y) (dual h v) = B g y v

namespace Target
variable (T : Target H B)

/-- The target group acts only on the oscillator in the tensor product. -/
def onTensor (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :
    H →* (CompletedTensor E F →L[ℂ] CompletedTensor E F) where
  toFun h := CompletedTensor.map (ContinuousLinearMap.id ℂ E) (T.act h)
  map_one' := by
    rw [map_one]
    exact CompletedTensor.map_id
  map_mul' h k := by
    rw [map_mul]
    exact CompletedTensor.map_comp (ContinuousLinearMap.id ℂ E) (T.act h)
      (ContinuousLinearMap.id ℂ E) (T.act k)

@[simp] theorem onTensor_pure (h : H) (x : E) (y : F) :
    T.onTensor E h (pureTensor x y) = pureTensor x (T.act h y) :=
  CompletedTensor.map_pure _ _ _ _

theorem adjoint_coeff (h : H) (g : G) (y : F) (v : V) :
    B g (T.act h y) v = B g y (T.dual h⁻¹ v) := by
  have he : T.act h⁻¹ (T.act h y) = y := by
    change (T.act h⁻¹ * T.act h) y = y
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  exact (T.covariant h⁻¹ g (T.act h y) v).symm.trans (by rw [he])

variable [MeasurableSpace G] {dg : Measure G} {C : ℝ}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  (I : MatrixIntegral dg A B p q C)

theorem adjoint (h : H) : Pairing.Adjoint I.form (T.onTensor E h).toLinearMap
    (CompletedTensor.map (ContinuousLinearMap.id ℂ U) (T.dual h⁻¹)).toLinearMap :=
  tensor_adjoint _ I.continuous_form (ContinuousLinearMap.id ℂ E) (T.act h)
    (ContinuousLinearMap.id ℂ U) (T.dual h⁻¹) (fun x y u v ↦ by
      simp only [I.formula,ContinuousLinearMap.id_apply,T.adjoint_coeff])

theorem invariant (h : H) (x y) :
    I.form (T.onTensor E h x) (CompletedTensor.map (ContinuousLinearMap.id ℂ U) (T.dual h) y) =
      I.form x y :=
  tensor_transport _ _ I.continuous_form I.continuous_form (ContinuousLinearMap.id ℂ E)
    (T.act h) (ContinuousLinearMap.id ℂ U) (T.dual h)
    (fun x y u v ↦ by simp only [I.formula,ContinuousLinearMap.id_apply,T.covariant]) x y

/-- The canonical representation on (6.9), in its given quotient topology. -/
def onQuotient :
    H →* ((CompletedTensor E F ⧸ I.form.ker) →L[ℂ] (CompletedTensor E F ⧸ I.form.ker)) where
  toFun h := ⟨(T.adjoint I h).action,(T.adjoint I h).continuous_action (T.onTensor E h).continuous⟩
  map_one' := by
    ext z
    obtain ⟨x,rfl⟩ := I.form.ker.mkQ_surjective z
    change I.form.ker.mkQ (T.onTensor E 1 x) = I.form.ker.mkQ x
    rw [map_one]
    rfl
  map_mul' h k := by
    ext z
    obtain ⟨x,rfl⟩ := I.form.ker.mkQ_surjective z
    change I.form.ker.mkQ (T.onTensor E (h*k) x) =
      I.form.ker.mkQ (T.onTensor E h (T.onTensor E k x))
    rw [map_mul]
    rfl

@[simp] theorem onQuotient_mk (h : H) (x) :
    T.onQuotient I h (I.form.ker.mkQ x) = I.form.ker.mkQ (T.onTensor E h x) := rfl

theorem realize_invariant (J : E →L⋆[ℂ] U) (L : F →L⋆[ℂ] V)
    (hL : ∀ h y, L (T.act h y) = T.dual h (L y)) (h : H) (x y) :
    I.form (T.onTensor E h y) (CompletedTensor.conjMap J L (T.onTensor E h x)) =
      I.form y (CompletedTensor.conjMap J L x) := by
  have he : CompletedTensor.conjMap J L (T.onTensor E h x) =
      CompletedTensor.map (ContinuousLinearMap.id ℂ U) (T.dual h) (CompletedTensor.conjMap J L x) :=
    CompletedTensor.conjMap_intertwine J L _ _ (hL h) x
  rw [he,T.invariant]

end Target
end BMSZ.Analysis.Positive
