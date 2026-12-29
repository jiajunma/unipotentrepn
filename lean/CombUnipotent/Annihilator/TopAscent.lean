import CombUnipotent.Annihilator.PairingStep
import CombUnipotent.Annihilator.FullWeights

/-! # A strict ascent at every nonidentity integral Weyl element
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

theorem strict_integral_ascent {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl]
    {η x : B.Weight} (hr : R.RegularWeight η) (hd : R.DominantWeight η)
    (hx : x ∈ R.weightGroup) (hs : R.RegularWeight x) (ht : R.DominantWeight x)
    (w : R.integralGroup η) (hne : w ≠ 1) :
  ∃ u : R.integralGroup η, R.pairing (w.val.val η) x < R.pairing (u.val.val η) x := by
  obtain ⟨a, ha⟩ := R.integral_chamber η hr hd w.val w.prop (fun e ↦ hne (Subtype.ext e))
  let s : R.integralGroup η :=
    ⟨R.reflection a.val, Subgroup.subset_closure ⟨a.val, a.prop, rfl⟩⟩
  have h : w.val.val η - η ∈ R.rootLattice := R.fullWeights.root.integral_le η w.prop
  have hi := R.moved_integral (R.lattice_integer h) a.val a.prop
  exact ⟨s * w, R.pairing_strict a.val ha hi (hx _ a.val.prop) hs ht⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
