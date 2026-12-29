import CombUnipotent.Annihilator.WeightCeiling
import CombUnipotent.Annihilator.NegativeSpan
import CombUnipotent.Annihilator.FiniteWeyl
import CombUnipotent.Annihilator.RegularShift
import CombUnipotent.Annihilator.OrbitAverage

/-! # A finite-dimensionality criterion by averaging simultaneous weights
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

open BMSZ.Counting.Continuation.Wall BMSZ.Theory

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem zero_mean_direction [Fintype R.weyl] :
    ∃ H : B.h, (∀ a : R.positive, 1 ≤ (a.val H).re) ∧
      ∀ μ : B.Weight, ∑ w : R.weyl, (w.val μ H).re = 0 := by
  obtain ⟨q, hq, hr, hd⟩ := R.regular_dominant_shift 0
  rw [zero_add] at hr hd
  have hp := R.pairing_dom (R.lattice_integer hq) hr hd
  let k := ∑ a : R.positive, (R.pairing a.val q)⁻¹
  let H := (k : ℂ) • R.direction q
  have hv (x : B.Weight) : (x H).re = k * R.pairing x q := by
    simp only [H, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, R.direction_eval]
  refine ⟨H, fun a ↦ ?_, fun μ ↦ ?_⟩
  · rw [hv]
    have he : (R.pairing a.val q)⁻¹ ≤ k :=
      Finset.single_le_sum (f := fun b : R.positive ↦ (R.pairing b.val q)⁻¹)
        (fun b _ ↦ inv_nonneg.mpr (hp b).le) (Finset.mem_univ a)
    simpa only [inv_mul_cancel₀ (hp a).ne'] using
      mul_le_mul_of_nonneg_right he (hp a).le
  · simp only [hv, ← Finset.mul_sum, R.sum_pairing_orbit, mul_zero]

/-- Stability of the set of weights suffices, with no hypothesis on
multiplicities. Negative generation was proved on the actual quotient. -/
theorem finite_of_weyl_weights {δ : B.Weight} {M : Fibre D.U}
    (hq : R.IsSimpleQuotient (δ + R.rho) M)
    (stable : ∀ μ : B.Weight, ∀ x ∈ B.spaceAt M μ, x ≠ 0 → ∀ w : R.weyl,
      ∃ y ∈ B.spaceAt M (w.val μ), y ≠ 0) : FiniteDimensional ℂ M.V := by
  have := R.finite_weyl
  let : Fintype R.weyl := Fintype.ofFinite _
  obtain ⟨H, hH, hz⟩ := R.zero_mean_direction
  let b := (δ H).re
  apply R.finite_of_lower_bound R.lowered hq hH (b - (Fintype.card R.weyl : ℝ) * b)
  intro μ x hx hn
  let f (w : R.weyl) := (w.val μ H).re
  have hu (w : R.weyl) : f w ≤ b := by
    obtain ⟨y, hy, hne⟩ := stable μ x hx hn w
    exact R.weight_ceiling R.lowered hq hH hy hne
  exact mean_lower f b hu (hz μ) 1

end BMSZ.Counting.Continuation.AV.Flag.Roots
