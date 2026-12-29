import CombUnipotent.Howe.JointEntries
import CombUnipotent.AC.SkewAction

/-!
# Change of defining space at a fixed signature

Two adapted bases give a complex isometry, also for the zero space.
This determines the change on the matrix Lie algebra. In the chosen
bases it preserves every entry.
-/

noncomputable section
namespace BMSZ.Howe.JointTest.Adaptation

open Module BMSZ.Theory.Paper.JAMS BMSZ.AC
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit
open Orbit Orbit.Levi Counting.Continuation BMSZ.Theory.Annihilator
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} {m : ℕ} {f : Family}
  (b : Adaptation P m f) (c : Adaptation Q m f)

def change : V ≃ₗ[ℂ] W := b.b.symm.trans c.b

theorem change_symm : (b.change c).symm = c.change b := rfl

theorem change_v (i : Fin m) : b.change c (b.v i) = c.v i := by
  change c.b (b.b.symm (b.b _)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem change_form (x y : V) :
    Q.B (b.change c x) (b.change c y) = P.B x y := by
  rw [← b.expand x,← b.expand y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,change_v,form]

theorem change_skew {X : End ℂ V} (h : X ∈ P.g) :
    (b.change c).conj X ∈ Q.g := by
  intro x y
  obtain ⟨x,rfl⟩ := (b.change c).surjective x
  obtain ⟨y,rfl⟩ := (b.change c).surjective y
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,change_form,change_form,h]

def lieChange : matrixLie P →ₗ⁅ℂ⁆ matrixLie Q where
  toLinearMap :=
    { toFun := fun x ↦ ⟨(b.change c).conj x.val,b.change_skew c x.prop⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (b.change c).conj x.val y.val)
      map_smul' := fun a x ↦ Subtype.ext (map_smul (b.change c).conj a x.val) }
  map_lie' := by
    intro x y
    apply Subtype.ext
    change (b.change c).conj (x.val.comp y.val - y.val.comp x.val) =
      ((b.change c).conj x.val).comp ((b.change c).conj y.val) -
        ((b.change c).conj y.val).comp ((b.change c).conj x.val)
    rw [map_sub,LinearEquiv.conj_comp,LinearEquiv.conj_comp]

theorem lieChange_apply (X : matrixLie P) (x : V) :
    (b.lieChange c X).val (b.change c x) = b.change c (X.val x) := by
  change (b.change c).conj X.val (b.change c x) = _
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

theorem lieChange_return (X : matrixLie P) :
    c.lieChange b (b.lieChange c X) = X := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (b.change c).symm ((b.lieChange c X).val (b.change c x)) = _
  rw [lieChange_apply,LinearEquiv.symm_apply_apply]

theorem lieChange_entry (X : matrixLie P) :
    c.entry (b.lieChange c X).val = b.entry X.val := by
  funext i j
  rw [entry,← change_v b c j,lieChange_apply]
  change (c.b.symm (c.b (b.b.symm _))) i = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end BMSZ.Howe.JointTest.Adaptation
