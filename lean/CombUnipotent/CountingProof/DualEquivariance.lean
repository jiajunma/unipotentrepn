import CombUnipotent.CountingProof.DualExponential
import CombUnipotent.CountingProof.DualChange

/-! # Equivariance of the group exponential

Transport both the Lie algebra and the group by the same isometry
of the complex standard spaces. The exponential commutes with these
changes of coordinates, including in the quotient by scalar signs.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {D : Model n f V} {D' : Model n f W}
variable {e : V ≃ₗ[ℂ] W}

theorem change_lie_mem (h : Coordinates D D' e) (X : lie D) :
    e.conj X.val ∈ lie D' := by
  rw [mem_lie]
  intro u v
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  change D'.B (e.conj X.val (e x)) (e y) = D'.B (e x) (-(e.conj X.val (e y)))
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, e.symm_apply_apply,
    e.symm_apply_apply, ← map_neg, h, h]
  exact (mem_lie D X.val).mp X.property x y

def changeLie (h : Coordinates D D' e) : lie D ≃ₗ⁅ℂ⁆ lie D' where
  toFun X := ⟨e.conj X.val, change_lie_mem h X⟩
  invFun Y := ⟨e.symm.conj Y.val, change_lie_mem h.symm Y⟩
  left_inv X := Subtype.ext (e.conj.symm_apply_apply X.val)
  right_inv Y := Subtype.ext (e.conj.apply_symm_apply Y.val)
  map_add' X Y := Subtype.ext (map_add e.conj X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul e.conj c X.val)
  map_lie' {X Y} := Subtype.ext (e.lieConj.map_lie X.val Y.val)

theorem changeLie_apply (h : Coordinates D D' e) (X : lie D) (x : V) :
    (changeLie h X).val (e x) = e (X.val x) := by
  change e.conj X.val (e x) = _
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]

theorem change_expLift (h : Coordinates D D' e) (X : lie D) :
    changeLinear h (expLift X) = expLift (changeLie h X) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  rw [changeLinear_apply]
  exact DFunLike.congr_fun (exponential_intertwine X (changeLie h X) e
    fun z ↦ (changeLie_apply h X z).symm) x

theorem change_exponential (h : Coordinates D D' e) (X : lie D) :
    changeGroup h (exponential X) = exponential (changeLie h X) := by
  rw [exponential, change_quotient, change_expLift, exponential]

end BMSZ.Counting.DualGroup
