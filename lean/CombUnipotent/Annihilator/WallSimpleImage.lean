import CombUnipotent.Annihilator.WallFibreOrder
import CombUnipotent.Annihilator.WallFactorOrbit
import CombUnipotent.Annihilator.WallSingleton
import CombUnipotent.Annihilator.TopHead

/-! # The only possible simple image under two positive translations
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem wall_simple_image [Fintype R.weyl] (Q : R.Lattice) (lam : B.Weight) (p q : Q.Q)
    (hr : R.RegularWeight (lam + p.val)) (hdp : R.DominantWeight (lam + p.val))
    (hd : R.DominantWeight (lam + q.val)) (a b : I → List I)
    (hb : ∀ w : R.weyl, Z.label (w.val (lam + p.val)) ∈ (Z.factors (w.val (lam + q.val))).flatMap b)
    (ha : ∀ w : R.weyl, ((Z.factors (w.val (lam + p.val))).flatMap a).Perm
      (Z.factors (w.val (lam + q.val))))
    (hdg : ∀ (w : R.weyl) j, j ∈ (b (Z.label (w.val (lam + q.val)))).flatMap a →
      j = Z.label (w.val (lam + q.val)))
    (hf : ∀ (w : R.weyl) i, i ∈ (Z.factors (w.val (lam + q.val))).flatMap b →
      ∃ v : R.weyl, Z.label (v.val (lam + q.val)) = Z.label (w.val (lam + q.val)) ∧
        i ∈ Z.factors (v.val (lam + p.val))) (u : R.weyl) :
    a (Z.label (u.val (lam + p.val))) = [] ∨
      a (Z.label (u.val (lam + p.val))) = [Z.label (u.val (lam + q.val))] := by
  refine Translation.of_separation (fun w : R.weyl ↦ Z.label (w.val (lam + p.val)))
    (fun w ↦ Z.label (w.val (lam + q.val))) (fun w ↦ Z.factors (w.val (lam + p.val)))
    (fun w ↦ Z.factors (w.val (lam + q.val))) a b hb (fun _ ↦ Z.head_occurs _)
    (Z.wall_factor_orbit _) ha hdg hf (fun _ ↦ Z.head_occurs _) (fun _ ↦ Z.head_count _) ?_ u
  intro u v hi hj
  have hp : (lam + p.val) - (lam + q.val) ∈ R.weightGroup := by
    rw [show lam + p.val - (lam + q.val) = p.val - q.val by abel]
    exact Q.integral (p-q).prop
  exact congrArg Z.label (Z.wall_separation Z.regular_translation hd hp hr hdp
    (Z.wall_component Q lam p q u v hi) hi hj)

end BMSZ.Counting.Continuation.AV.Standards
