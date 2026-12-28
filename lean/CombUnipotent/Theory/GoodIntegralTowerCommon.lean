import CombUnipotent.Theory.GoodIntegralTowerEnvelope

/-! # A common integrable envelope on the entire product -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

attribute [local instance] ClassicalGroup.σfinite

namespace Kernel

variable {S A : Stage} {n m : ℕ} {X : Smooth A}
    (T : Theta S X m) (y v : Model T.l) (L : Kernel A n) {θ : ℝ}

theorem next_envelope (hθ : 0 ≤ θ) (hd : (n + 1 : ℕ) * θ < S.sig.kind.delta)
    (b : L.Bounded θ) : (L.next T y v).Envelope θ := by
  obtain ⟨U,hU⟩ := b
  let e := ↑(n+1 : ℕ) * θ
  have he : 0 ≤ e := mul_nonneg (Nat.cast_nonneg _) hθ
  have eu : A.order - n * θ - θ = A.order - e := by
    unfold e
    push_cast
    ring
  let V : Radial A (A.order - e) := ⟨(U.weight θ).val,(U.weight θ).cont,
    (U.weight θ).pos,by rw [← eu]; exact (U.weight θ).growth⟩
  obtain ⟨f,hf,hfi,hfo⟩ := uniform_oscillator T y v he hd V
  let q := fun g ↦ f g * Real.exp (A.sig.kind.alpha * θ * radius A.toClassicalGroup g)
  have hq : Continuous q := hf.mul
    ((continuous_const.mul (radius_continuous A.toClassicalGroup)).rexp)
  have hm (h g) : multiplier T y v θ h g ≤ q g :=
    mul_le_mul_of_nonneg_right (hfo h g) (Real.exp_pos _).le
  have hp (g) : 0 ≤ q g := (multiplier_nonneg T y v θ 1 g).trans (hm _ _)
  let P := fun z : A.G × L.space.H ↦ q z.1 * L.moment θ z.1 z.2
  have hc : Measurable P := (hq.measurable.comp measurable_fst).mul (L.joint_meas θ)
  have hu (g : A.G) : (∫ a, P (g,a) ∂L.space.μ) ≤ f g * V.onGroup g := by
    dsimp only [P]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hU g).2 (hp g)).trans_eq ?_
    unfold q
    rw [mul_assoc]
    rfl
  have a := nested (p := P) (μ := A.dg) (ν := L.space.μ) hc
    (fun z ↦ mul_nonneg (hp _) (L.pos θ _ _)) (fun g ↦ (hU g).1.const_mul (q g)) hfi hu
  refine ⟨P,a.1,fun h ⟨g,z⟩ ↦ ?_⟩
  rw [next_moment]
  exact mul_le_mul_of_nonneg_right (hm h g) (L.pos θ g z)

end Kernel

end BMSZ.Theory.GoodIntegral.TowerBounds
