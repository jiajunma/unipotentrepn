import CombUnipotent.Annihilator.PairTrans
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.RealPermutation

/-! # Changing simple representatives for real pairs
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F} {I J : Type}

namespace HCModule.Equivalent
variable {X Y : HCModule S}

theorem symm (h : X.Equivalent Y) : Y.Equivalent X := by
  obtain ⟨e, ha, hk⟩ := h
  refine ⟨e.symm, ?_, ?_⟩
  · intro a v
    apply e.injective
    rw [e.apply_symm_apply, ha, e.apply_symm_apply]
  · intro k v
    apply e.injective
    rw [e.apply_symm_apply, hk, e.apply_symm_apply]

theorem generalized (h : X.Equivalent Y) {χ : TypeAPacket.Character D.U}
    (hx : Generalized χ X.M) : Generalized χ Y.M := by
  obtain ⟨e, he, _⟩ := h
  exact hx.image e.toLinearMap e.surjective he

end HCModule.Equivalent

namespace RealLabels
variable (X : RealLabels S I) (Y : RealLabels S J)

/-- The bijection defined by isomorphism of both actions. -/
def relabel : I ≃ J where
  toFun i := (Y.exhaustive (X.obj i) (X.simple i)).choose
  invFun j := (X.exhaustive (Y.obj j) (Y.simple j)).choose
  left_inv i := (X.distinct i _
    ((Y.exhaustive (X.obj i) (X.simple i)).choose_spec.trans
      (X.exhaustive _ (Y.simple _)).choose_spec)).symm
  right_inv j := (Y.distinct j _
    ((X.exhaustive (Y.obj j) (Y.simple j)).choose_spec.trans
      (Y.exhaustive _ (X.simple _)).choose_spec)).symm

theorem relabel_spec (i : I) : (X.obj i).Equivalent (Y.obj (X.relabel Y i)) :=
  (Y.exhaustive (X.obj i) (X.simple i)).choose_spec

theorem relabel_character (i : I) (χ : TypeAPacket.Character D.U) :
    Generalized χ (X.obj i).M ↔ Generalized χ (Y.obj (X.relabel Y i)).M :=
  ⟨(X.relabel_spec Y i).generalized, (X.relabel_spec Y i).symm.generalized⟩

end RealLabels

end BMSZ.Counting.Continuation.AV
