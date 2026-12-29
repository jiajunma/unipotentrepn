import CombUnipotent.Annihilator.DufloWitness
import CombUnipotent.Annihilator.WallLift
import CombUnipotent.Annihilator.LeftOrder

/-! # Surviving Weyl representatives without a primitive-ideal input
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem live_orbit_iff (Q : R.Lattice) (lam : B.Weight) (q : Q.Q)
    (hd : R.DominantWeight (lam + q.val)) (J : TwoSidedIdeal D.U) :
  (∃ w : R.weyl, (Y.obj (Z.label (w.val (lam + q.val)))).ann = J) ↔
    ∃ w : R.weyl, Disjoint (R.descents lam w) (Q.wall lam q : Set _) ∧
      Z.ideal (lam + q.val) w = J := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv, -⟩ := Standards.wall_lift Q lam q hd w
    refine ⟨v, hv.1, ?_⟩
    show (Y.obj (Z.label (v.val (lam + q.val)))).ann = J
    rw [hv.2]
    exact hw
  · rintro ⟨w, -, hw⟩
    exact ⟨w, hw⟩

end BMSZ.Counting.Continuation.AV.Standards
