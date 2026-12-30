import CombUnipotent.LeviExtension.PairedSymbolGrading
import CombUnipotent.LeviExtension.EffectiveFamily

/-! # One odd power recovers the grading on both sides of the comparison -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [Ring Y] [Algebra ℂ Y] [FiniteDimensional ℂ Y]
    (j : X →ₗ[ℂ] Y) (a : Y) (e : G → Y ≃ₐ[ℂ] Y)
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} {u : S ⊗[ℂ] X} {q₀ v₀ : Ω ⊗[ℂ] Y}

/-- One odd power recovers the grading on both sides of the comparison. -/
theorem paired_symbol_power (hj : ∀ x y, j (x*y) = j x * j y)
    (ha : a ^ 3 = a) (hl : ∀ x, a * j x = 0) (hr : ∀ x, j x * a = 0)
    (hc : d*c = 1) (hc₀ : d₀*c₀ = 1) (hd : ((fun _ : G ↦ d), d₀) ∈ B)
    (hu : IsNilpotent u) (hq : q₀ ^ 3 = q₀)
    (hl₀ : q₀ * v₀ = 0) (hr₀ : v₀ * q₀ = 0) (hv : IsNilpotent v₀)
    (hX : pairedCoordinates B (symbol j a e c u) (c₀ • q₀ + v₀)) :
    pairedCoordinates B (fun g ↦ (1 : S) ⊗ₜ[ℂ] e g a) q₀ := by
  obtain ⟨n, hn⟩ := hu
  obtain ⟨m, hm⟩ := hv
  have hu' : u ^ (n + m) = 0 :=
    pow_eq_zero_of_le (by omega : n ≤ n + m) hn
  have hv' : v₀ ^ (2 * (n + m) + 1) = 0 :=
    pow_eq_zero_of_le (by omega : m ≤ 2 * (n + m) + 1) hm
  have h := paired_symbol_grading hX hd (2 * (n + m) + 1)
  simp_rw [symbol_power j a e hj ha hl hr hc hu',
    split_scalar hq hl₀ hr₀ (even_two_mul (n + m)) hv' hc₀] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
