import CombUnipotent.Annihilator.WallCoroot
import CombUnipotent.Annihilator.WallMinimum

/-! # A nonsurviving label has a positive integral reflection in its wall fibre
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem regular_integral_step (ν : B.Weight) (hr : R.RegularWeight ν)
    (hd : R.DominantWeight ν) (a : R.positive) (ha : R.integral ν a.val) :
    ∃ k : ℕ, ν (R.coroot a.val) = (k : ℂ) + 1 := by
  obtain ⟨n,hn⟩ := ha
  cases n with
  | negSucc n => exact (hd _ a.prop n (by simpa using hn)).elim
  | ofNat n =>
    cases n with
    | zero => exact (hr _ a.prop (by simpa using hn)).elim
    | succ k => exact ⟨k, by simpa using hn⟩

theorem wall_root_step (Q : R.Lattice) (lam : B.Weight) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (w : R.weyl) (hw : ¬ Disjoint (R.descents lam w) (Q.wall lam q : Set _)) :
    ∃ (z : R.weyl) (b : R.positive) (k : ℕ),
      w.val (lam+q.val) = z.val (lam+q.val) ∧
      w.val (lam+p.val) (R.coroot b.val) = (k : ℂ) + 1 ∧
      R.reflect b (w.val (lam+p.val)) = z.val (lam+p.val) := by
  obtain ⟨s, ⟨a,ha,hs,hp⟩,hfix⟩ := Set.not_disjoint_iff.mp hw
  obtain ⟨k,hk⟩ := R.regular_integral_step _ hr hdp a ((integral_shift Q lam p a.prop).mpr ha.1)
  refine ⟨w * s.val, ⟨w.val a.val,hp⟩, k, ?_, (R.positive_transport w a hp _).trans hk, ?_⟩
  · exact congrArg w.val (show s.val.val (lam + q.val) = lam + q.val from hfix).symm
  · rw [hs]
    exact R.reflect_positive_image w a hp _

end BMSZ.Counting.Continuation.AV.Flag.Roots
