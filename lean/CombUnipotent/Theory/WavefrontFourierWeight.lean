import CombUnipotent.Theory.WavefrontFourierAffine

/-! # A joint polynomial bound for pullbacks -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P]
    {μ : Measure P} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem weight_jet (φ : 𝓢(H,ℂ)) (k n : ℕ) :
    ∃ D : ℝ, ∀ z, (1 + ‖z‖)^k * ‖iteratedFDeriv ℝ n φ z‖ ≤ D :=
  ⟨_,fun z ↦ SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n))
    (le_refl k) (le_refl n) φ z⟩

theorem weight_arithmetic {x w r u v D B M Q : ℝ} {n k d : ℕ}
    (hx : 0 ≤ x) (hw : 0 < w) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hex : x ≤ D * r) (hew : w ≤ B * r)
    (heu : u ≤ v * M^n) (hQ : r^(k+d) * v ≤ Q) :
    x^k * u ≤ (D^k * B^d * M^n * Q) * (w^d)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (D*r)^k * (v*M^n) * (B*r)^d := by
      have hc := mul_le_mul_of_nonneg_left heu (pow_nonneg hx k)
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
      gcongr
    _ = D^k * B^d * M^n * (r^(k+d)*v) := by rw [mul_pow,mul_pow,pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
