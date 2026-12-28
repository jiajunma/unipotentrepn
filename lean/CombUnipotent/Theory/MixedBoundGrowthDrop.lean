import CombUnipotent.Theory.MixedBoundGrowthTelescope

/-! # Strict decrease of the integral growth degree -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Module Submodule

variable {R : Type} [Ring R] [Algebra ℂ R] {I J : TwoSidedIdeal R}
  {V W : Submodule ℂ R} {n d : ℕ}


theorem Growth.raise {e : ℕ} (h : Growth I d) (hd : d ≤ e) : Growth I e := by
  intro V hv h₁
  obtain ⟨C,hC⟩ := h V hv h₁
  exact ⟨C,fun n ↦ (hC n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd))⟩

theorem drop [IsNoetherianRing R] (hp : Prime I) (h : I < J) (hj : J ≠ ⊤)
    (hg : Growth I d) : ∃ e < d, Growth J e := by
  cases d with
  | zero =>
    have hv : (ℂ ∙ (1:R)).FG := Submodule.fg_span_singleton _
    have ho : 1 ≤ ℂ ∙ (1:R) := Submodule.one_le.mpr (Submodule.mem_span_singleton_self _)
    obtain ⟨C,hC⟩ := majorant hp h hg hv ho
    have he := hC C
    rw [pow_zero,mul_one] at he
    have hn := positive hj hv ho C
    exact (Nat.not_succ_le_self C (le_trans (Nat.le_mul_of_pos_right _ hn) he)).elim
  | succ d =>
    refine ⟨d,Nat.lt_succ_self d,fun V hv h₁ ↦ ?_⟩
    obtain ⟨C,hC⟩ := majorant hp h hg hv h₁
    refine ⟨C,fun n ↦ Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n+1)⟩
    rw [mul_comm (n+1) (C * _),mul_assoc,← pow_succ]
    exact hC n

end BMSZ.Theory.MixedBound
