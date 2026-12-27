import CombUnipotent.Analysis.SymplecticCompactAction
import CombUnipotent.Analysis.SymplecticCoordinates

/-! # Compact frame changes without a covering representation hypothesis -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.CompactFrame
open Module Real Heisenberg
open scoped InnerProductSpace

variable {l : ℕ}

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  (F : Adapted C l) (hd : C.d = -1)

theorem extend {g h : C.realGroup} (he : ∀ x, g.val (F.vec x) = h.val (F.vec x)) : g = h := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  obtain ⟨x,y,rfl⟩ := F.decompose v
  rw [map_add,map_smul,map_add,map_smul,he,he]

def rep : K l →* C.realGroup where
  toFun k := ⟨F.lift (U k),(F.lift_compact _ (comm k) hd).1⟩
  map_one' := by
    apply extend F
    intro x
    change F.lift (U 1) (F.vec x) = F.vec x
    rw [F.lift_vec]
    rfl
  map_mul' k j := by
    apply extend F
    intro x
    change F.lift (U (k*j)) (F.vec x) = F.lift (U k) (F.lift (U j) (F.vec x))
    rw [F.lift_vec,F.lift_vec,F.lift_vec]
    rfl

theorem value (k : K l) (x : Phase l) : (rep F hd k).val (F.vec x) = F.vec (U k x) :=
  F.lift_vec _ _

def cover : Cover F (K l) where
  rep := rep F hd
  compact k := F.lift_compact _ (comm k) hd
  onto p hp := by
    obtain ⟨k,hk⟩ := onto _ (F.commutes p hp)
    refine ⟨k,extend F fun x ↦ ?_⟩
    rw [value,hk]
    exact F.act_vec p x
  action := oscillator l
  implements k x z := by
    rw [oscillator_point]
    have h : F.act (rep F hd k) x = U k x := by
      apply F.injective
      rw [F.act_vec,value]
    rw [h]

end BMSZ.Analysis.Symplectic.CompactFrame
