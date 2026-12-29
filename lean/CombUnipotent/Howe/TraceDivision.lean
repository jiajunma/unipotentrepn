import CombUnipotent.Howe.TraceFourier

/-!
# Division of a compactly supported smooth Fourier test

Only the topological support needs to avoid the zeros. The quotient
is defined by zero at every point where the denominator vanishes.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}
open scoped ContDiff

theorem test_division {p : Box n → ℂ} (hp : ContDiff ℝ ∞ p)
    (φ : 𝓢(Box n, ℂ)) (hφ : HasCompactSupport φ)
    (hn : ∀ x ∈ tsupport φ, p x ≠ 0) :
    ∃ ψ : 𝓢(Box n, ℂ), HasCompactSupport ψ ∧
      tsupport ψ ⊆ tsupport φ ∧ ∀ x, p x * ψ x = φ x := by
  let v := fun x ↦ φ x * (p x)⁻¹
  have hv : HasCompactSupport v := hφ.mul_right (f' := fun x ↦ (p x)⁻¹)
  have hd : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact ((φ.smooth ⊤).contDiffAt.mul (hp.contDiffAt.inv (hn _ hx)))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change φ y = 0 at hy
    change φ y * _ = 0
    rw [hy,zero_mul]
  refine ⟨hv.toSchwartzMap hd,hv,?_,fun x ↦ ?_⟩
  · apply closure_mono
    exact fun x hx hf ↦ hx (show φ x * _ = 0 by rw [show φ x = 0 from hf,zero_mul])
  change p x * (φ x * (p x)⁻¹) = φ x
  by_cases he : φ x = 0
  · rw [he,zero_mul,mul_zero]
  have hx := hn x (subset_closure (show x ∈ Function.support φ from he))
  rw [mul_comm (φ x),← mul_assoc,mul_inv_cancel₀ hx,one_mul]

theorem spectral_division {p : Box n → ℂ} (hp : ContDiff ℝ ∞ p)
    (φ : 𝓢(Box n, ℂ)) (hφ : HasCompactSupport (raw n φ))
    (hn : ∀ x ∈ tsupport (raw n φ), p x ≠ 0) :
    ∃ ψ : 𝓢(Box n, ℂ), ∀ x, p x * raw n ψ x = raw n φ x := by
  obtain ⟨u,_,_,hu⟩ := test_division hp _ hφ hn
  refine ⟨(raw n).symm u,fun x ↦ ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply,hu]

end BMSZ.Howe.Scale
