import CombUnipotent.Fock.CovariantAction

/-! # The noncompact direction from the ordinary tensor action -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

variable {I J : Type} [DecidableEq I] [DecidableEq J]

theorem low_positive (i : I) (z : Plane) :
    standard (J := J) low (Pi.single (.inl i,false) z) = Pi.single (.inl i,true) (0,z.1) := by
  funext ⟨s,e⟩
  rw [standard_apply]
  rcases s with k|k
  · by_cases h : k = i <;> cases e <;>
      simp [Pi.single_apply,block,LinearEquiv.conj_apply_apply,polar,low,action,dual,act,h]
  · cases e <;>
      simp [block,LinearEquiv.conj_apply_apply,polar,low,action,dual,act]

theorem low_negative (j : J) (z : Plane) :
    standard (I := I) low (Pi.single (.inr j,false) z) = Pi.single (.inr j,true) (z.2,0) := by
  funext ⟨s,e⟩
  rw [standard_apply]
  rcases s with k|k
  · cases e <;>
      simp [block,LinearEquiv.conj_apply_apply,polar,low,action,dual,act]
  · by_cases h : k = j <;> cases e <;>
      simp [Pi.single_apply,block,LinearEquiv.conj_apply_apply,polar,low,action,dual,act,h]

variable [Fintype I] [Fintype J]

namespace Differential

variable (D : Differential I J)

theorem low_positive_comm (i : I) (z : Plane) (p : Poly I J) :
    D.ρ (lift low) (symbolAt (.inl i,false) z p) -
      symbolAt (.inl i,false) z (D.ρ (lift low) p) = symbolAt (.inl i,true) (0,z.1) p := by
  have h := D.covariance (lift low) (Pi.single (.inl i,false) z)
  change _ = symbol (standard low (Pi.single (.inl i,false) z)) at h
  rw [low_positive,symbol_single,symbol_single] at h
  exact DFunLike.congr_fun h p

theorem low_negative_comm (j : J) (z : Plane) (p : Poly I J) :
    D.ρ (lift low) (symbolAt (.inr j,false) z p) -
      symbolAt (.inr j,false) z (D.ρ (lift low) p) = symbolAt (.inr j,true) (z.2,0) p := by
  have h := D.covariance (lift low) (Pi.single (.inr j,false) z)
  change _ = symbol (standard low (Pi.single (.inr j,false) z)) at h
  rw [low_negative,symbol_single,symbol_single] at h
  exact DFunLike.congr_fun h p

theorem low_raising (p : Poly I J) :
    D.ρ (lift low) (compact D.rank false p) -
      compact D.rank false (D.ρ (lift low) p) = D.ρ (lift low) p := by
  have h := D.lie (lift low) (lift (diagonal false))
  rw [bracket_lift,low_bracket,compact_direction] at h
  exact DFunLike.congr_fun h.symm p

/-- The normalization z C − w D fixes both constants in the root
operator. In particular the coefficient of pair creation is nonzero. -/
def direction : Direction I J (-1) 1 where
  R := D.rank
  L := D.ρ (lift low)
  pos_create i p := by
    have h := D.low_positive_comm i (1,0) p
    simpa [symbolAt,sub_eq_iff_eq_add',add_comm] using h
  pos_annihilate i p := by
    have h := D.low_positive_comm i (0,1) p
    simp [symbolAt] at h
    exact neg_add_eq_zero.mp h
  neg_create j p := by
    have h := D.low_negative_comm j (1,0) p
    simpa [symbolAt,sub_eq_zero] using h
  neg_annihilate j p := by
    have h := D.low_negative_comm j (0,1) p
    simp [symbolAt] at h
    rw [one_smul,eq_sub_iff_add_eq]
    calc
      _ = _ := congrArg (_ + ·) h.symm
      _ = _ := by abel
  bracket := D.low_raising

theorem root_direction : D.ρ (lift low) = root (-1) 1 := D.direction.root_eq

end Differential

end BMSZ.UnitaryFock.Covariant
