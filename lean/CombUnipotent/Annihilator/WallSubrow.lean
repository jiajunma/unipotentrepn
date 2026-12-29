import CombUnipotent.Annihilator.WallFibreCount
import CombUnipotent.Annihilator.WallGenuine
import CombUnipotent.Annihilator.WallFactorOrbit
import CombUnipotent.Annihilator.WallUnique
import CombUnipotent.Annihilator.SimpleDiscrete

/-! # Surviving columns from proper inclusions inside each wall fibre
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

/-- It suffices to exhibit a proper Verma submodule with the same wall
parameter for every nonsurviving row. All rows of the conclusion are kept. -/
theorem column_of_subrow (Q : R.Lattice) (lam : B.Weight) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (hd : R.DominantWeight (lam+q.val))
    (h : ∀ w : R.weyl, ¬ Disjoint (R.descents lam w) (Q.wall lam q : Set _) →
      ∃ z : R.weyl, w.val (lam+q.val) = z.val (lam+q.val) ∧
      ∃ l : List I, (Z.factors (w.val (lam+p.val))).Perm
        (Z.label (w.val (lam+p.val)) :: (l ++ Z.factors (z.val (lam+p.val)))))
    (v : R.weyl) (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _))
    (u : R.weyl) : Z.mult (lam+q.val) u v = Z.mult (lam+p.val) u v := by
  have := R.finite_weyl
  obtain ⟨a, ha, hs⟩ := Z.wall_factors Q lam p q hr hdp hd
  refine Translation.fibre_count
    (fun w : R.weyl ↦ Z.label (w.val (lam+p.val)))
    (fun w : R.weyl ↦ Z.label (w.val (lam+q.val)))
    (fun w : R.weyl ↦ Z.factors (w.val (lam+p.val)))
    (fun w : R.weyl ↦ Z.factors (w.val (lam+q.val))) a
    (fun w ↦ Disjoint (R.descents lam w) (Q.wall lam q : Set _))
    (fun _ ↦ Z.head_occurs _) (Z.wall_factor_orbit _) ha hs ?_ ?_ v hv u
  · intro a b ha hb he
    exact R.wall_unique Q lam q hd a b ha hb (Z.label_injective R.lowered R.positive_cartan he)
  · intro w hw
    obtain ⟨z, hz, hl⟩ := h w hw
    exact ⟨z, congrArg Z.factors hz, hl⟩

end BMSZ.Counting.Continuation.AV.Standards
