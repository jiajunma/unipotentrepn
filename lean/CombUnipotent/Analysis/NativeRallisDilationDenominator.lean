import CombUnipotent.Analysis.NativeRallisDilationAbsolute

/-! # The normalized compact pairing and its uniform nonvanishing -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

open Diagonal.Forms
variable {ψ : u.frame.native.large →* ℂ} {Y Y' : Sections R}
  (B : ScalarSection u ψ Y) (y : Y.X)

variable (B' : ScalarSection u (reciprocal ψ) Y') (b : Y'.X)

def denominator (n : ℕ) := ∫ x, scaled B y n x * B'.compact b x ∂R.dk

theorem denominator_eq (hc : Continuous ψ) (n : ℕ) :
    denominator B y B' b n = ∫ x, B.compact y x *
      (B'.compact (Y'.τ (back u n).val b) x / gamma ψ n) ∂R.dk := by
  unfold denominator
  simp only [scaled_value,div_mul_eq_mul_div,mul_div_assoc',integral_div]
  rw [SiegelCharacter.adjoint B B' hc]
  rfl

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

theorem denominator_test (hc : Continuous ψ) (m : ℕ) (f : C(R.native.K,ℂ))
    (D E : ℝ) (j : ℕ) (ht : ∀ x, B.compact y x = f x * ((height e x ^ m : ℝ) : ℂ) *
      ((taper D E (defect e x) ^ j : ℝ) : ℂ)) (n : ℕ) :
    denominator B y B' b n = ∫ x, test B' b f e m n x *
      ((taper D E (defect e x) ^ j : ℝ) : ℂ) ∂R.dk := by
  rw [denominator_eq B y B' b hc n]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [ht,test]; ring)

section
variable {t : ℝ} (hψ : PowerControl ψ t)

include hψ e in
theorem estimates_of_control (hb : B'.compact b 1 = 1) :
    ∃ (z : Y.X) (c H : ℝ), FiniteOrbit R.native.K.subtype Y.τ z ∧ 0 < c ∧ 0 ≤ H ∧
      ∀ n, c ≤ ‖denominator B z B' b n‖ ∧ (∫ x, ‖scaled B z n x‖ ∂R.dk) ≤ H ∧
        (∫ x, ‖scaled B z n x‖ * displacement e x ∂R.dk) ≤ (1/2:ℝ)^n * H := by
  obtain ⟨f,hf,ht,hi⟩ := compact_point (u := u) hψ.continuous
  obtain ⟨N,hN⟩ := even_degree t
  obtain ⟨D,E,j,c,_,hc,h⟩ := normalized_lower_of_control B' b f e hψ hN hb hi ht
  obtain ⟨z,hz,he⟩ := seed e B f hf ht N D E j
  have ha := attenuated_seed B z e (2*N) f D E j he
  obtain ⟨H,hH,h'⟩ := absolute_bounds_of_control B z e hψ hN ha
  refine ⟨z,c,H,hz,hc,hH,fun n ↦ ⟨?_,h' n⟩⟩
  rw [denominator_test B z B' b e hψ.continuous _ f D E j he]
  exact h n

end

variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (hψ : u.frame.native.Natural ψ)

include hs hv hψ e in
theorem estimates (hb : B'.compact b 1 = 1) :
    ∃ (z : Y.X) (c H : ℝ), FiniteOrbit R.native.K.subtype Y.τ z ∧ 0 < c ∧ 0 ≤ H ∧
      ∀ n, c ≤ ‖denominator B z B' b n‖ ∧ (∫ x, ‖scaled B z n x‖ ∂R.dk) ≤ H ∧
        (∫ x, ‖scaled B z n x‖ * displacement e x ∂R.dk) ≤ (1/2:ℝ)^n * H :=
  estimates_of_control B B' b e (power_control hs hv hψ) hb

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
