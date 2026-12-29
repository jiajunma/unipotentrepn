import CombUnipotent.Annihilator.HighestVector
import CombUnipotent.Annihilator.SimpleLowering
import CombUnipotent.Annihilator.RootStringFull

/-! # The root string identities in an arbitrary enveloping algebra module
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (M : Fibre D.U)

theorem root_action {α : B.Weight} {x : D.L} (hx : B.HasRoot α x) (H : B.h) (v : M.V) :
    M.d (D.gen H.val) (M.d (D.gen x) v) =
      M.d (D.gen x) (M.d (D.gen H.val) v) + α H • M.d (D.gen x) v := by
  have h := commutator_action M H.val x v
  rw [hx.2 H, map_smul, map_smul, LinearMap.smul_apply] at h
  rw [sub_eq_iff_eq_add.mp h.symm, add_comm]

theorem pair_action {h e f : D.L} (hef : ⁅e,f⁆ = h) (v : M.V) :
    M.d (D.gen e) (M.d (D.gen f) v) =
      M.d (D.gen f) (M.d (D.gen e) v) + M.d (D.gen h) v := by
  have t := commutator_action M e f v
  rw [hef] at t
  rw [sub_eq_iff_eq_add.mp t.symm, add_comm]

variable (R : B.Roots)

theorem coroot_steps (a : R.positive) {e f : D.L}
    (he : B.HasRoot a.val e) (hf : B.HasRoot (-a.val) f) :
    let H := M.d (D.gen (R.coroot a.val).val)
    let E := M.d (D.gen e)
    let F := M.d (D.gen f)
    (∀ z, H (E z) = E (H z) + (2 : ℂ) • E z) ∧
      ∀ z, H (F z) = F (H z) + (-2 : ℂ) • F z := by
  constructor
  · simpa only [R.pair _ a.prop] using root_action M he (R.coroot a.val)
  · simpa only [LinearMap.neg_apply, R.pair _ a.prop] using root_action M hf (R.coroot a.val)

end BMSZ.Counting.Continuation.AV.Flag.Roots
