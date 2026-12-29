import CombUnipotent.Analysis.NativeRallisDilationTranslated
import CombUnipotent.Analysis.NativeRallisDilationEnvelope

/-! # The zeroth and first moments before normalizing by the dual integral -/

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

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

def Attenuated (m : ℕ) : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ ∀ x, ‖B.compact y x‖ ≤ height e x ^ m * W

theorem attenuated_seed (m : ℕ) (f : C(R.native.K,ℂ)) (D E : ℝ) (j : ℕ)
    (ht : ∀ x, B.compact y x = f x * ((height e x ^ m : ℝ) : ℂ) *
      ((taper D E (defect e x) ^ j : ℝ) : ℂ)) :
    Attenuated B y e m := by
  let l : C(R.native.K,ℂ) := ⟨fun x ↦ ((taper D E (defect e x) ^ j : ℝ) : ℂ),
    (finite_taper e D E j).cont⟩
  refine ⟨‖f‖ * ‖l‖,by positivity,fun x ↦ ?_⟩
  rw [ht,norm_mul,norm_mul,Complex.norm_of_nonneg (pow_nonneg (height_nonneg _ _) _)]
  have hx := height_nonneg e x
  change ‖f x‖ * height e x^m * ‖l x‖ ≤ _
  rw [mul_comm (‖f x‖),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (f.norm_coe_le_norm _) (l.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    (pow_nonneg hx _)

section
variable {t : ℝ} (hψ : PowerControl ψ t)

include hψ in
theorem absolute_bounds_of_control {m : ℕ} (hm : t + 1 ≤ (m : ℝ))
    (hy : Attenuated B y e m) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n,
      (∫ x, ‖scaled B y n x‖ ∂R.dk) ≤ H ∧
      (∫ x, ‖scaled B y n x‖ * displacement e x ∂R.dk) ≤ (1/2:ℝ)^n * H := by
  obtain ⟨W,hW,hw⟩ := hy
  obtain ⟨L,hL,h⟩ := both_upper_of_control e hψ hm
  have hp := (regularity e).2.2.1
  refine ⟨L*W*R.dk.real Set.univ,by positivity,fun n ↦ ⟨?_,?_⟩⟩
  · have ht := abs_bound B y hψ.continuous n (fun _ ↦ 1) continuous_const
      (fun _ ↦ zero_le_one) (a := L*W)
    simp only [mul_one] at ht
    refine ht (fun p x z hz ↦ ?_)
    refine (mul_le_mul_of_nonneg_left (hw x) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h n p x z hz).1 hW
  rw [← mul_assoc]
  refine abs_bound B y hψ.continuous n _ (regularity e).2.1 hp (fun p x z hz ↦ ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw x)
    (norm_nonneg _)) (hp z)).trans ?_
  rw [← mul_assoc,mul_right_comm _ W,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n p x z hz).2 hW

end

variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (hψ : u.frame.native.Natural ψ)

include hs hv hψ in
theorem absolute_bounds {m : ℕ} (hm : dualPower s xs + 1 ≤ (m : ℝ))
    (hy : Attenuated B y e m) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n,
      (∫ x, ‖scaled B y n x‖ ∂R.dk) ≤ H ∧
      (∫ x, ‖scaled B y n x‖ * displacement e x ∂R.dk) ≤ (1/2:ℝ)^n * H :=
  absolute_bounds_of_control B y e (power_control hs hv hψ) hm hy

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
