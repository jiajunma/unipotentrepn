import CombUnipotent.Unitary.GradedRead

/-! # Transpose reverses exactly the even-length row signs -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

variable {C : Sides V} {D : Sides W}

def Sides.dual (C : Sides V) : Sides (Module.Dual ℂ V) where
  p b := (C.p b).dualMap
  same b f := by ext x; simp [dualMap_apply,C.same]
  other b f := by
    ext x
    have he : C.p b (C.p (!b) x) = 0 := by simpa using C.other (!b) x
    simp [dualMap_apply,he]
  sum f := by
    ext x
    simp only [LinearMap.add_apply,dualMap_apply,← map_add,C.sum]

theorem Reverses.dual (h : Reverses C T) : Reverses C.dual T.dualMap := by
  intro b f
  ext x
  have he : C.p b (T x) = T (C.p (!b) x) := by simpa using h (!b) x
  change f (T (C.p (!b) x)) = f (C.p b (T x))
  rw [he]

theorem dual_pow (T : Module.End ℂ V) (i : ℕ) : T.dualMap ^ i = (T^i).dualMap := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ,ih,pow_succ' T,Module.End.mul_eq_comp,Module.End.mul_eq_comp,
      dualMap_comp_dualMap]

theorem projected_dual (h : Reverses C T) (i : ℕ) (b : Bool) :
    finrank ℂ (image C.dual T.dualMap i b) = finrank ℂ (image C T i (move i b)) := by
  have he : (C.p b).comp (T^i) = (T^i).comp (C.p (move i b)) := by
    ext x
    rw [comp_apply,comp_apply,← h.powers,move_twice]
  unfold image
  rw [dual_pow]
  change finrank ℂ (range ((T^i).dualMap.comp (C.p b).dualMap)) = _
  rw [dualMap_comp_dualMap,he,finrank_range_dualMap_eq_finrank_range]

theorem ranks_dual (h : Reverses C T) (i : ℕ) :
    ranks C.dual T.dualMap i = if i%2 = 0 then ranks C T i else (ranks C T i).swap := by
  unfold ranks
  rw [projected_dual h,projected_dual h]
  by_cases hi : i%2 = 0
  · rw [ite_eq_left hi,show move i true = true by simp [move,hi],
      show move i false = false by simp [move,hi]]
  · rw [ite_eq_right hi,show move i true = false by simp [move,hi],
      show move i false = true by simp [move,hi]]
    rfl

theorem Label.dual (h : Label C T F) : Label C.dual T.dualMap (oppose F) := by
  refine ⟨h.odd.dual,?_,?_⟩
  · intro i
    rw [oppose_cols,← h.shape,powerRank,powerRank,dual_pow,
      finrank_range_dualMap_eq_finrank_range]
  · funext i
    rw [oppose_powers,ranks_dual h.odd,h.powers]

end BMSZ.TypeA.Induction.Graded
