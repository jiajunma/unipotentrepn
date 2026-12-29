import CombUnipotent.Howe.CartanSteps
import CombUnipotent.Analysis.IntegralCycleFamilyHeightGrowth
import CombUnipotent.Analysis.OpenCellCompactCoordinatesContinuous
import CombUnipotent.Analysis.NativeMass

/-!
# Matrix bounds for constructing smooth duals

The argument applies to every continuous homomorphism to a normed
ring, including the endomorphism ring of the zero vector space.
For a defining matrix and its inverse use the same constants.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Symplectic.RadialGrowth Real

variable {A : ClassicalGroup}

theorem norm_growth {D : Type*} [NormedRing D]
    (ρ : A.G →* D) (hρ : Continuous ρ) :
    ∃ (c : ℝ) (p : ℕ), 1 ≤ c ∧ ∀ g : A.G, ‖ρ g‖ ≤ c * weight A.native.coord g ^ p := by
  obtain ⟨D,hD,hd⟩ := A.compact_steps
  obtain ⟨c,hc⟩ := hD.exists_bound_of_continuousOn hρ.continuousOn
  obtain ⟨p,hp⟩ := exists_nat_gt c
  have h (x) (hx : x ∈ D) : ‖ρ x‖ ≤ exp p :=
    (hc x hx).trans (hp.le.trans (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)))
  refine ⟨exp ((p:ℝ)*3),p,one_le_exp_iff.mpr (by positivity),fun g ↦ ?_⟩
  obtain ⟨k,x,l,n,hk,hx,hl,hn,hm,he⟩ := hd g
  have hb : ‖ρ (x ^ n)‖ ≤ exp p ^ n := by
    rw [map_pow]
    exact (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) (h x hx) _)
  calc
    ‖ρ g‖ = ‖ρ k * ρ (x ^ n) * ρ l‖ := by rw [he,map_mul,map_mul]
    _ ≤ exp p * exp p ^ n * exp p :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (h k hk) hb (norm_nonneg _) (exp_pos _).le)) (h l hl)
          (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      rw [weight,← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add,← exp_add]
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) p)]

namespace NativeCoordinates

variable (M : Metric A)

theorem two_norms :
    ∃ (c : ℝ) (p : ℕ), 1 ≤ c ∧ ∀ g : A.G,
      ‖action (S := A) M.e g‖ ≤ c * weight A.native.coord g ^ p ∧
      ‖action (S := A) M.e g⁻¹‖ ≤ c * weight A.native.coord g ^ p := by
  obtain ⟨c,p,hc,hp⟩ := norm_growth (A := A) _ (coordinates (S := A) M.e).cont
  refine ⟨c,p,hc,fun g ↦ ⟨hp g,?_⟩⟩
  have h := hp g⁻¹
  rwa [weight,A.mass_inverse] at h

end NativeCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
