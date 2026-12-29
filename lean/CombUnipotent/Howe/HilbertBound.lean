import CombUnipotent.Howe.AmplitudeL2
import CombUnipotent.Analysis.SchwartzCoordinates

/-!
# A Hilbert bound for every continuous Schwartz seminorm

Use a norming functional, wave packet reconstruction and the
weighted square integral estimate. No choice of a Hilbert basis
or a separate assertion of nuclearity is needed.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter OpenCell.Kernel OpenCell.Frechet
open scoped SchwartzMap InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local instance schwartz_poly_hilbert {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    PolynormableSpace ℂ 𝓢(X,ℂ) := (schwartz_withSeminorms ℂ X ℂ).toPolynormableSpace

theorem hilbert_bound (g : 𝓢(V,ℂ)) (hg : (∫ x, g x * g x) = 1)
    (p : Seminorm ℂ 𝓢(V,ℂ)) (hp : Continuous p) :
    ∃ T : 𝓢(V,ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (V × V)), ∀ f, p f ≤ ‖T f‖ := by
  obtain ⟨k,C,hC,hu⟩ := (packet_poly g).bound p hp
  obtain ⟨m,hm⟩ := weight_square V
  let c := C * ‖hm.toLp _‖
  refine ⟨(c : ℂ) • weightedAnalysis g (m+k),fun f ↦ ?_⟩
  obtain ⟨L,hL,he⟩ := norming hp f
  have h (z : V × V) : ‖amplitude g f z * L (packet g z)‖ ≤
      C * ((wt z ^ m)⁻¹ * ‖weighted g (m+k) f z‖) := by
    rw [norm_mul,weighted_norm,pow_add,← mul_assoc (wt z ^ m)⁻¹,← mul_assoc (wt z ^ m)⁻¹,
      inv_mul_cancel₀ (pow_pos (wt_pos z) m).ne',one_mul]
    refine (mul_le_mul_of_nonneg_left ((hL _).trans (hu z)) (norm_nonneg _)).trans_eq ?_
    ring
  change p f ≤ ‖(c : ℂ) • weightedAnalysis g (m+k) f‖
  rw [norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ c from mul_nonneg hC (norm_nonneg _)),← he,
    recover_linear g f hg L]
  exact product_estimate hm (weighted_square g (m+k) f)
    ((packet_poly g).applied g f L).1 hC h

open BMSZ.Analysis.Heisenberg.Fourier

theorem gaussian_bound (d : ℕ) (p : Seminorm ℂ 𝓢(E d,ℂ)) (hp : Continuous p) :
    ∃ T : 𝓢(E d,ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (E d × E d)), ∀ f, p f ≤ ‖T f‖ :=
  hilbert_bound (gaussian d) (gaussian_unit d) p hp

end BMSZ.Analysis.Heisenberg.Kernel
