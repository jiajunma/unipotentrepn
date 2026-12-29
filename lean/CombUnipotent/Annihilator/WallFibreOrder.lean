import CombUnipotent.Annihilator.WallRayOrder
import CombUnipotent.Annihilator.TranslationReduction
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.TopBound

/-! # Separation by the weak order at the wall
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem wall_component (Q : R.Lattice) (lam : B.Weight)
    (p q : Q.Q)
    (u v : R.weyl)
    (hi : Z.label (u.val (lam+p.val)) ∈ Z.factors (v.val (lam+p.val))) :
  v⁻¹ * u ∈ R.integralGroup (lam + q.val) := by
  rw [Flag.Roots.integral_eq Q lam q]
  apply Q.transfer R.root_geometry lam p v u
  exact Z.linkage _ _ hi

theorem wall_separation [Fintype R.weyl] (ht : Z.RegularTranslation) {z p : B.Weight} (hd : R.DominantWeight z)
    (hp : p - z ∈ R.weightGroup)
    (hr : R.RegularWeight p)
    (hdp : R.DominantWeight p) {u v : R.weyl} (hg : v⁻¹ * u ∈ R.integralGroup z)
    (hi : Z.label (u.val p) ∈ Z.factors (v.val p))
    (hj : Z.label (v.val z) ∈ Z.factors (u.val z)) :
  v.val z = u.val z := by
  obtain ⟨x, hx, hrx, hdx⟩ := R.root_geometry.dominant 0
  rw [zero_add] at hrx hdx
  have hx' := R.pairing_dom (R.lattice_integer hx) hrx hdx
  have hle := Z.wall_pairing_le ht hd hp hr hdp hx' hg hi
  by_contra hne
  exact (not_lt_of_ge hle) (Z.factor_increases_pairing hx' hj (Ne.symm hne))

end BMSZ.Counting.Continuation.AV.Standards
