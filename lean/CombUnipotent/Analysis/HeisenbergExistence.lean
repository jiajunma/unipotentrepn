import CombUnipotent.Analysis.HeisenbergOpenLift

/-! # Eliminating a singular position block by rank-one shears -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Canonical
open Siegel

variable (E : Canonical l)

def turn (L : Endo l) (hL : SelfAdj L) : Canonical l where
  act := ((ContinuousLinearMap.fst ℝ _ _ + L.comp (ContinuousLinearMap.snd ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)).comp E.act
  form x y := by
    change alternating ((E.act x).1 + L (E.act x).2,(E.act x).2)
      ((E.act y).1 + L (E.act y).2,(E.act y).2) = _
    rw [← E.form x y]
    simp only [alternating,dot_add,dot_comm (E.act y).2 (L _),dot_comm (E.act x).2 (L _),
      hL (E.act x).2 (E.act y).2]
    ring

theorem turn_lift (L : Endo l) (hL : SelfAdj L)
    (h : ∃ T, (E.turn L hL).Implements T) : ∃ T, E.Implements T := by
  obtain ⟨T,hT⟩ := h
  let H := horizontal L hL
  refine ⟨T.trans H.undo,fun w ↦ ?_⟩
  change H.sym.symm (T.sym w) = _
  apply H.sym.injective
  rw [MulEquiv.apply_symm_apply,hT,show H.sym (E.point w) = _ from horizontal_sym _ _ _]
  rfl

def rankOne (v : Coord l) : Endo l :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ dot v p • v
      map_add' := fun x y ↦ by simp only [dot_add,add_smul]
      map_smul' := fun x y ↦ by simp only [dot_smul,mul_smul,RingHom.id_apply] }

theorem rank_adj (v : Coord l) : SelfAdj (rankOne v) := by
  intro x y
  change dot (dot v x • v) y = dot (dot v y • v) x
  rw [smul_dot,smul_dot,mul_comm]

def defect := LinearMap.ker E.a.toLinearMap

theorem reduce {x : Coord l} (hx : E.a x = 0) (hne : x ≠ 0) :
    (E.turn _ (rank_adj (E.c x))).defect < E.defect := by
  have hc : E.c x ≠ 0 := by
    intro h
    have hz : E.act (x,0) = E.act 0 := by rw [E.blocks,hx,h]; simp
    exact hne (congrArg Prod.fst (E.injective hz))
  have hp : dot (E.c x) (E.c x) ≠ 0 := fun h ↦ hc (dotProduct_self_eq_zero.mp h)
  constructor
  · intro y hy
    change E.a y + dot (E.c x) (E.c y) • E.c x = 0 at hy
    have h := congrArg (dot (E.c x)) hy
    rw [dot_add,E.ac,hx,dot_zero,zero_add,dot_smul,dot_zero] at h
    rw [(mul_eq_zero.mp h).resolve_right hp,zero_smul,add_zero] at hy
    exact hy
  · intro h
    have hy := h (show x ∈ E.defect from hx)
    change E.a x + dot (E.c x) (E.c x) • E.c x = 0 at hy
    rw [hx,zero_add] at hy
    exact smul_ne_zero hp hc hy

/-- Every real linear symplectic transformation acts on the Schwartz model,
uniquely up to a unit scalar. -/
theorem exists_implementer (E : Canonical l) : ∃ T, E.Implements T := by
  by_cases h : E.defect = ⊥
  · let A := (LinearEquiv.ofInjectiveEndo E.a.toLinearMap (LinearMap.ker_eq_bot.mp h)
      ).toContinuousLinearEquiv
    exact ⟨E.openLift A (fun _ ↦ rfl),fun _ ↦ rfl⟩
  · obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    apply E.turn_lift _ (rank_adj (E.c x))
    exact exists_implementer _
termination_by Module.finrank ℝ E.defect
decreasing_by exact Submodule.finrank_lt_finrank_of_lt (E.reduce hx hn)

end Canonical

end BMSZ.Analysis.Heisenberg
