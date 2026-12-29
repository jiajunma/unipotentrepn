import CombUnipotent.Annihilator.BorelCriterion
import CombUnipotent.Annihilator.BorelOrbit

/-! # The precise remaining existence statement in Duflo's theorem
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData}

/-- The chosen simple witness need not be the one initially exhibiting
primitivity. Only its annihilator is prescribed. -/
def Flag.HasBorelWitness (B : Flag D) (J : TwoSidedIdeal D.U) : Prop :=
  ∃ M : Fibre D.U, M.Simple ∧ M.ann = J ∧
    ∃ W : Submodule ℂ M.V, B.BorelStable M W ∧ FiniteDimensional ℂ W ∧ W ≠ ⊥

namespace Standards
variable {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem same_ann_label (c : Central R) {ν : B.Weight} {J : TwoSidedIdeal D.U}
    (h : PrimitiveAt (c.χ ν) J) {M : Fibre D.U} (hs : M.Simple)
    (ha : M.ann = J) {W : Submodule ℂ M.V}
    (hw : B.BorelStable M W) (hf : FiniteDimensional ℂ W) (hn : W ≠ ⊥) :
  ∃ w : R.weyl, Equivalent M (Y.obj (Z.label (w.val ν))) := by
  obtain ⟨μ, hμ⟩ := R.simple_quotient_of_borel hs hw hf hn
  have e := R.unique_quotient hμ (Z.quotient μ)
  have ho := h.1
  rw [← ha, e.ann_eq] at ho
  have horb : ∃ w : R.weyl, w.val ν = μ := by
    apply Z.orbit_of_head c R.centre_orbits
    exact ho
  obtain ⟨w, hwμ⟩ := horb
  refine ⟨w, ?_⟩
  rw [hwμ]
  exact e

theorem ideal_iff_borel (c : Central R) {ν : B.Weight} {J : TwoSidedIdeal D.U}
    (h : PrimitiveAt (c.χ ν) J) :
    (∃ w : R.weyl, (Y.obj (Z.label (w.val ν))).ann = J) ↔ B.HasBorelWitness J := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, Y.simple _, hw, Y.borel_in_label _⟩
  · rintro ⟨M, hs, ha, W, hw, hf, hn⟩
    obtain ⟨w, he⟩ := Z.same_ann_label c h hs ha hw hf hn
    exact ⟨w, he.ann_eq.symm.trans ha⟩

theorem duflo_iff_borel (c : Central R) :
    Z.DufloAt c ↔ ∀ ν J, PrimitiveAt (c.χ ν) J → B.HasBorelWitness J :=
  ⟨fun d ν J h ↦ (Z.ideal_iff_borel c h).mp (d ν J h),
   fun d ν J h ↦ (Z.ideal_iff_borel c h).mpr (d ν J h)⟩

theorem live_iff_borel (c : Central R) (Q : R.Lattice) (lam : B.Weight) (q : Q.Q)
    (hd : R.DominantWeight (lam + q.val)) (J : TwoSidedIdeal D.U) :
    (∃ w : R.weyl, Disjoint (R.descents lam w) (Q.wall lam q : Set _) ∧
        Z.ideal (lam + q.val) w = J) ↔
      PrimitiveAt (c.χ (lam + q.val)) J ∧ B.HasBorelWitness J := by
  rw [← Z.live_orbit_iff Q lam q hd J]
  constructor
  · intro he
    have h : PrimitiveAt (c.χ (lam + q.val)) J := by
      obtain ⟨w, rfl⟩ := he
      exact Z.primitive c R.centre_orbits _ w
    exact ⟨h, (Z.ideal_iff_borel c h).mp he⟩
  · exact fun h ↦ (Z.ideal_iff_borel c h.1).mpr h.2

end Standards

end BMSZ.Counting.Continuation.AV
