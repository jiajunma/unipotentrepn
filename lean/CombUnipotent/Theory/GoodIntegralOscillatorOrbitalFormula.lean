import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalWeight

/-! # Disintegration of the averaged self-pairing on the original coordinate space -/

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


namespace Orbital
variable {G X : Type} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  {dg : Measure G} {dx : Measure X} {f : G → X → ℂ}

def square (dg : Measure G) (f : G → X → ℂ) (x : X) :=
  Complex.normSq (phase dg f x) * ‖f 1 x‖ * ∫ g, ‖f g x‖ ∂dg

omit [MeasurableSpace X] in
theorem square_nonneg (x : X) : 0 ≤ square dg f x :=
  mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (norm_nonneg _))
    (integral_nonneg fun _ ↦ norm_nonneg _)

omit [MeasurableSpace X] in
theorem integrate_left (x : X) :
    (∫ g, f g x * conj (f 1 x) ∂dg) = ∫ g, left dg f g x ∂dg := by
  unfold left
  rw [integral_mul_const,integral_mul_const,integral_const_mul,
    integral_complex_ofReal,normalized]

omit [MeasurableSpace X] in
theorem integrate_right (x : X) :
    (∫ g, right dg f g x ∂dg) = (square dg f x : ℂ) := by
  unfold right square
  rw [integral_const_mul,integral_conj,← normalized,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_mul,← Complex.mul_conj]
  ring

variable [SFinite dg] [SFinite dx] [MeasurableMul G] [dg.IsMulLeftInvariant]
  [MeasurableInv G] [dg.IsInvInvariant] (M : Motion dx f) (h : absolute dg dx f)

include M h in
theorem disintegrate :
    (∫ g, ∫ x, f g x * conj (f 1 x) ∂dx ∂dg) = ((∫ x, square dg f x ∂dx : ℝ) : ℂ) := by
  rw [integral_integral_swap (raw_integrable M h)]
  simp_rw [integrate_left]
  rw [← integral_integral_swap (left_integrable M h)]
  simp_rw [exchange M]
  rw [integral_inv_eq_self (fun g ↦ ∫ x, right dg f g x ∂dx) dg,
    integral_integral_swap (right_integrable M h)]
  simp_rw [integrate_right,integral_complex_ofReal]

include M h in
theorem nonnegative :
    Positive.Nonnegative (∫ g, ∫ x, f g x * conj (f 1 x) ∂dx ∂dg) := by
  rw [disintegrate M h]
  exact ⟨integral_nonneg fun _ ↦ square_nonneg _,rfl⟩

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
