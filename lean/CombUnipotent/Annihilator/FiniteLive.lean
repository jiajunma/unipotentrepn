import CombUnipotent.Annihilator.DufloFinite
import CombUnipotent.Annihilator.DufloCriterion

/-! # Surviving Weyl representatives in finite codimension
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem finite_live (c : Central R) (Q : R.Lattice) (lam : B.Weight) (q : Q.Q)
    (hd : R.DominantWeight (lam + q.val)) {J : TwoSidedIdeal D.U}
    (h : PrimitiveAt (c.χ (lam + q.val)) J) (hf : FiniteDimensional ℂ (D.U ⧸ MixedBound.space J)) :
  ∃ w : R.weyl, Disjoint (R.descents lam w) (Q.wall lam q : Set _) ∧
      Z.ideal (lam + q.val) w = J := by
  exact (Z.live_orbit_iff Q lam q hd J).mp (Z.duflo_finite_quotient c h hf)

end BMSZ.Counting.Continuation.AV.Standards
