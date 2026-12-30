import CombUnipotent.LeviExtension.LaurentShift
import CombUnipotent.LeviExtension.LaurentSectionValue
import CombUnipotent.LeviExtension.LaurentShiftUp
import CombUnipotent.LeviExtension.LaurentShiftDown

/-! # Integer-power relation for monomials in the quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Integer-power relation for monomials in the quotient. -/
theorem laurent_zpow_relation (c : Ω) (hc : c ≠ 0) :
    let T := laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))
    let R := LinearMap.range T
    let q := Submodule.mkQ R
    ∀ (i : ℤ) (u : U),
      q (Finsupp.single i u) = (c ^ i) • q (Finsupp.single (0 : ℤ) u) := by
  dsimp only
  let q := Submodule.mkQ (LinearMap.range
    (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))))
  change ∀ (i : ℤ) (u : U),
    q (Finsupp.single i u) = c ^ i • q (Finsupp.single (0 : ℤ) u)
  intro i u
  have hstep : ∀ t : ℤ,
      q (Finsupp.single t u) = c ^ t • q (Finsupp.single (0 : ℤ) u) →
      q (Finsupp.single (t + 1) u) =
        c ^ (t + 1) • q (Finsupp.single (0 : ℤ) u) := by
    intro t ih
    have hup := laurent_shift_up (Ω := Ω) (U := U) c t u
    change q (Finsupp.single (t + 1) u) =
      c • q (Finsupp.single t u) at hup
    have hs : c * c ^ t = c ^ (t + 1) := by
      calc
        c * c ^ t = c ^ t * c := mul_comm _ _
        _ = c ^ (t + 1) := by rw [zpow_add₀ hc t 1, zpow_one]
    rw [hup, ih, ← mul_smul, hs]
  have hback : ∀ t : ℤ,
      q (Finsupp.single t u) = c ^ t • q (Finsupp.single (0 : ℤ) u) →
      q (Finsupp.single (t - 1) u) =
        c ^ (t - 1) • q (Finsupp.single (0 : ℤ) u) := by
    intro t ih
    have hdown := laurent_shift_down (Ω := Ω) (U := U) c hc (t - 1) u
    change q (Finsupp.single (t - 1) u) =
      c⁻¹ • q (Finsupp.single ((t - 1) + 1) u) at hdown
    rw [sub_add_cancel] at hdown
    have hs : c⁻¹ * c ^ t = c ^ (t - 1) := by
      rw [sub_eq_add_neg, zpow_add₀ hc t (-1), zpow_neg, zpow_one]
      exact mul_comm _ _
    rw [hdown, ih, ← mul_smul, hs]
  refine Int.induction_on i ?_ ?_ ?_
  · simp
  · intro j ih
    simpa only [Nat.cast_add, Nat.cast_one] using hstep (j : ℤ) ih
  · intro j ih
    exact hback (-(j : ℤ)) ih

end BMSZ.Theory.LeviExtension.Effective
