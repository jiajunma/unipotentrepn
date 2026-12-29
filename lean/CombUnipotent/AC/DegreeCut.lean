import CombUnipotent.AC.GradedLevels

/-! # Degreewise vanishing without a completion or a t-adic limit -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {H : Ideal B} [H.IsTwoSided]
  {z : Parameter B}


namespace Degrees

variable (D : Degrees z H) {r : ℕ}

/-- In degree d the level r+d+1 is zero. -/
theorem cut (hs : z.Separated H) (he : z.Exhausts H r) (d : ℕ) {x : B}
    (hx : x ∈ z.level H (r+d+1)) : D.part d x = 0 := by
  have aux (k : ℕ) :
      ∃ y ∈ z.level H (r+(d+1+k)), D.part d x = D.part d y := by
    induction k with
    | zero => exact ⟨x,hx,rfl⟩
    | succ k ih =>
      obtain ⟨y,hy,ey⟩ := ih
      obtain ⟨a,ha⟩ := Parameter.approximate he (d+1+k) hy
      refine ⟨y-z.t^(d+1+k)*a,ha,?_⟩
      rw [ey,map_sub,D.small _ _ _ (by omega),sub_zero]
  apply hs
  intro k
  obtain ⟨y,hy,e⟩ := aux k
  rw [e]
  have hm : Antitone (z.level H) := antitone_nat_of_succ_le (z.decreasing H)
  exact hm (show k ≤ r+(d+1+k) by omega) (D.graded_level _ _ hy)

include D in
/-- A single level lies in tB, uniformly over all degrees. -/
theorem bound (hs : z.Separated H) (he : z.Exhausts H r) : z.level H (r+1) ≤ z.power 1 := by
  intro x hx
  obtain ⟨s,hsum⟩ := D.decompose x
  rw [← hsum]
  apply Submodule.sum_mem
  intro d _
  obtain ⟨y,hy,he'⟩ := Parameter.deeper he d hx
  have h := D.graded_power 1 d he'
  rw [map_sub,D.cut hs he d hy,sub_zero] at h
  exact h

end Degrees

end BMSZ.AC.Saturation
