import CombUnipotent.Annihilator.DufloCriterion

/-! # The Borel witness for real pairs, without a connectedness assumption
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem real_borel_iff (c : Central R) {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
    {X : HCModule S} (hs : X.Simple) (Q : R.Lattice) (lam : B.Weight) (q : Q.Q)
    (hd : R.DominantWeight (lam + q.val)) (hc : Generalized (c.χ (lam + q.val)) X.M) :
  (∃ w : R.weyl, Disjoint (R.descents lam w) (Q.wall lam q : Set _) ∧
      Z.ideal (lam + q.val) w = X.M.ann) ↔
    B.HasBorelWitness X.M.ann := by
  rw [Z.live_iff_borel c Q lam q hd X.M.ann]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨HCModule.primitive hs hc, h⟩

end BMSZ.Counting.Continuation.AV.Standards
