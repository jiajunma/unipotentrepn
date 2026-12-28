import CombUnipotent.Theory.GoodIntegralOscillatorCircleModes

/-! # Fourier averages in the topology of smooth scalar sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)

include B hψ in
theorem integrate (κ : R.native.K → ℂ) (hκ : Continuous κ) (x : L.X) :
    ∃ y, ∀ f : L.X →L[ℂ] ℂ,
      f y = ∫ a, κ a * f (L.τ (R.native.K.subtype a) x) ∂R.dk := by
  have hc : Continuous (fun k ↦ κ k⁻¹) := hκ.comp continuous_inv
  obtain ⟨y,hy⟩ := (CW.ModuleOf.scalar B hψ (.inl rfl)).accepts _ hc x
  refine ⟨y,fun f ↦ ?_⟩
  rw [hy,← integral_inv_eq_self (μ := R.dk)
    (fun a ↦ κ a * f (L.τ (R.native.K.subtype a) x))]
  simp only [map_inv]

variable (χ : R.native.K →* ℂ) (hχ : Continuous χ)

include hψ hχ in
theorem project (x : L.X) (n : ℤ) :
    ∃ y, (∀ f : L.X →L[ℂ] ℂ,
        f y = ∫ a, χ a ^ n * f (L.τ (R.native.K.subtype a) x) ∂R.dk) ∧
      ∀ a, B.compact y a = χ a ^ (-n) * (∫ k, χ k ^ n * B.compact x k ∂R.dk) := by
  obtain ⟨y,hy⟩ := integrate B hψ _ (SiegelFourier.cont χ hχ n) x
  refine ⟨y,hy,fun a ↦ ?_⟩
  have h := hy ((ContinuousMap.evalCLM ℂ a).comp B.compact)
  change B.compact y a = (∫ k, χ k ^ n * B.compact (L.τ (R.native.K.subtype k) x) a ∂R.dk) at h
  rw [h,zpow_neg]
  apply mul_left_cancel₀ (zpow_ne_zero n (SiegelFourier.nonzero χ a))
  rw [mul_inv_cancel_left₀ (zpow_ne_zero n (SiegelFourier.nonzero χ a)),← integral_const_mul,
    ← integral_mul_left_eq_self (μ := R.dk) (fun k ↦ χ k ^ n * B.compact x k) a]
  simp only [SiegelFourier.translate,map_mul,mul_zpow,mul_assoc]

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
