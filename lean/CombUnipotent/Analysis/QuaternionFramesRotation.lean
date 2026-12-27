import CombUnipotent.Analysis.QuaternionFramesWeights

/-! # Products of unitary Heisenberg frames -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Implementer
open Real

variable {l : ℕ} {S T : Implementer l}

/-- The symmetric product cancels both central terms without imposing
linearity on the given automorphism of the Heisenberg group. -/
theorem ray_add (q p x y : Coord l) (t : ℝ) :
    rayPoint (q+x) (p+y) t =
      rayPoint q p (t/2) * rayPoint x y t * rayPoint q p (t/2) := by
  simp only [rayPoint,Point.mul_def,dot_add,add_dot,dot_smul,smul_dot]
  refine Point.ext ?_ ?_ ?_
  · ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · ring

theorem UnitaryFrame.rays (hs : S.UnitaryFrame) (v w : Coord l) :
    ∃ q p, (∀ t, S.sym (rayPoint q p t) = rayPoint v w t) ∧
      (∀ t, S.sym (rayPoint (-p) q t) = rayPoint (-w) v t) := by
  obtain ⟨a,b,ha,hb⟩ := hs v
  obtain ⟨c,d,hc,hd⟩ := hs w
  have hneg (t : ℝ) : S.sym (rayPoint (-c) (-d) t) = qline (-w) t := by
    simpa only [rayPoint,smul_neg,neg_smul,qline] using hc (-t)
  refine ⟨a + -d,b+c,?_,?_⟩
  · intro t
    rw [ray_add,map_mul,map_mul,ha,hd]
    simpa only [qline,pline,rayPoint,smul_zero,add_zero,zero_add] using
      (ray_add v 0 0 w t).symm
  · intro t
    rw [neg_add,ray_add,map_mul,map_mul,hb,hneg]
    simpa only [qline,pline,rayPoint,smul_zero,add_zero,zero_add] using
      (ray_add 0 v (-w) 0 t).symm

theorem UnitaryFrame.trans (hs : S.UnitaryFrame) (ht : T.UnitaryFrame) :
    (S.trans T).UnitaryFrame := by
  intro v
  obtain ⟨q,p,hq,hp⟩ := ht v
  obtain ⟨x,y,hx,hy⟩ := hs.rays q p
  exact ⟨x,y,fun t ↦ (congrArg T.sym (hx t)).trans (hq t),
    fun t ↦ (congrArg T.sym (hy t)).trans (hp t)⟩

end BMSZ.Analysis.Heisenberg.Implementer
