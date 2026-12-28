import CombUnipotent.Theory.GoodIntegralTowerNested

/-! # Propagating exponential integrability on products of arbitrary depth -/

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

theorem next_bounded (hθ : 0 ≤ θ) (hd : (n + 1 : ℕ) * θ < S.sig.kind.delta)
    (b : L.Bounded θ) : (L.next T y v).Bounded θ := by
  obtain ⟨U,hU⟩ := b
  let e := ↑(n+1 : ℕ) * θ
  have he : 0 ≤ e := mul_nonneg (Nat.cast_nonneg _) hθ
  have eu : A.order - n * θ - θ = A.order - e := by
    unfold e
    push_cast
    ring
  let V : Radial A (A.order - e) := ⟨(U.weight θ).val,(U.weight θ).cont,
    (U.weight θ).pos,by rw [← eu]; exact (U.weight θ).growth⟩
  obtain ⟨W,hw⟩ := integrated T y v he hd V
  refine ⟨W,fun h ↦ ?_⟩
  let P : A.G × L.space.H → ℝ := (L.next T y v).moment θ h
  have hi (g : A.G) : Integrable (fun a ↦ P (g,a)) L.space.μ := by
    simp only [P,next_moment]
    exact (hU g).1.const_mul _
  have hu (g : A.G) :
      (∫ a, P (g,a) ∂L.space.μ) ≤ ‖osc T y v h g‖ * V.onGroup g := by
    simp only [P,next_moment]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hU g).2 (multiplier_nonneg T y v θ h g)).trans_eq ?_
    rw [multiplier,mul_assoc]
    rfl
  have a := nested (p := P) (μ := A.dg) (ν := L.space.μ)
    ((L.next T y v).moment_meas θ h) ((L.next T y v).pos θ h) hi (hw h).1 hu
  exact ⟨a.1,a.2.trans (hw h).2⟩

end Kernel

end BMSZ.Theory.GoodIntegral.TowerBounds
