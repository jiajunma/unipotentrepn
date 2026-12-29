import CombUnipotent.Analysis.NativeRallisDilationMargin

/-! # Uniform estimates for both weighted compact integrands -/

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
  (B' : ScalarSection u (reciprocal ψ) Y') (b : Y'.X) (f : C(R.native.K,ℂ))

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)
section
variable {t : ℝ} (hψ : PowerControl ψ t)

include hψ

theorem both_upper_of_control {m : ℕ} (hm : t + 1 ≤ (m : ℝ)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (n : ℕ) (p : u.frame.native.large) (x y : R.native.K),
      Factors n p x y → ‖dualRatio ψ n p‖ * height e x ^ m ≤ H ∧
        ‖dualRatio ψ n p‖ * height e x ^ m * displacement e y ≤ (1/2:ℝ)^n * H := by
  obtain ⟨C,hC,hd,hδ,h⟩ := bounds e
  obtain ⟨W,hW,hw⟩ := two_powers hC hm
  have hc : 0 < C := by linarith
  refine ⟨max W (C*W*C),le_max_of_le_left hW,fun n p x y ht ↦ ?_⟩
  obtain ⟨hl,hu⟩ := h n p x y ht
  have hp := ratio_pos n p
  have hx := height_nonneg e x
  obtain ⟨ha,hb⟩ := hw _ _ hp hl hx (by rw [← height_move e ht]; exact hd y)
  rw [hψ.size]
  refine ⟨ha.trans (le_max_left _ _),?_⟩
  let w := ratio n p ^ t * height e x ^ m
  have hw' : 0 ≤ w := by unfold w; positivity
  change w * ratio n p ≤ W at hb
  have hδ' := (regularity e).2.2.1 x
  calc w * displacement e y
    _ ≤ w * ((1/2:ℝ)^n * C * ratio n p * displacement e x) :=
      mul_le_mul_of_nonneg_left hu hw'
    _ = (1/2:ℝ)^n * (C * (w*ratio n p) * displacement e x) := by ring
    _ ≤ (1/2:ℝ)^n * (C * W * C) := by have := hδ x; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem test_upper_of_control {m : ℕ} (hm : t + 1 ≤ (m : ℝ)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n x, ‖test B' b f e m n x‖ ≤ H := by
  obtain ⟨W,hW,hw⟩ := both_upper_of_control e hψ hm
  refine ⟨W * (‖f‖ * ‖B'.compact b‖),by positivity,fun n x ↦ ?_⟩
  obtain ⟨p,y,ht⟩ := factors_exist (u := u) n x
  have ha := (hw n p x y ht).1
  rw [test_factors B' b f e m ht,norm_mul,norm_mul,
    Complex.norm_of_nonneg (pow_nonneg (height_nonneg _ _) _),norm_mul]
  exact mul_le_mul ha
    (mul_le_mul (f.norm_coe_le_norm _) ((B'.compact b).norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)) (by positivity) hW

theorem normalized_lower_of_control {m : ℕ} (hm : t + 1 ≤ (m : ℝ))
    (hb : B'.compact b 1 = 1) (hf : f 1 = 1) (ht : Covariant (restricted ψ) f) :
    ∃ (D E : ℝ) (j : ℕ) (c : ℝ), E < D ∧ 0 < c ∧ ∀ n,
      c ≤ ‖∫ x, test B' b f e m n x *
        ((taper D E (defect e x) ^ j : ℝ) : ℂ) ∂R.dk‖ := by
  obtain ⟨a,ha,hu⟩ := test_margin_of_control B' b f e hψ m hb hf
  obtain ⟨W,hW,hw⟩ := test_upper_of_control B' b f e hψ hm
  have hi : defect e 1 = 0 := (defect_zero e _).mpr u.frame.native.large.one_mem
  obtain ⟨ε,hε,h⟩ := uniform_real (regularity e).1 (defect_cont e) (defect_nonneg e)
    (S := wall u) (fun x hx ↦ (defect_zero e x).mp hx)
    (test_cont B' b f e m) (test_one B' b f e hb hf m)
    (test_fixed B' b f e hψ.continuous ht m) hu
  exact polynomial_lower R.dk (defect_cont e) (defect_nonneg e) hi (test_cont B' b f e m)
    (half_pos ha) hW hw hε h

end

variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (hψ : u.frame.native.Natural ψ)

include hs hv hψ

theorem both_upper {m : ℕ} (hm : dualPower s xs + 1 ≤ (m : ℝ)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (n : ℕ) (p : u.frame.native.large) (x y : R.native.K),
      Factors n p x y → ‖dualRatio ψ n p‖ * height e x ^ m ≤ H ∧
        ‖dualRatio ψ n p‖ * height e x ^ m * displacement e y ≤ (1/2:ℝ)^n * H :=
  both_upper_of_control e (power_control hs hv hψ) hm

theorem test_upper {m : ℕ} (hm : dualPower s xs + 1 ≤ (m : ℝ)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n x, ‖test B' b f e m n x‖ ≤ H :=
  test_upper_of_control B' b f e (power_control hs hv hψ) hm

theorem normalized_lower {m : ℕ} (hm : dualPower s xs + 1 ≤ (m : ℝ))
    (hb : B'.compact b 1 = 1) (hf : f 1 = 1) (ht : Covariant (restricted ψ) f) :
    ∃ (D E : ℝ) (j : ℕ) (c : ℝ), E < D ∧ 0 < c ∧ ∀ n,
      c ≤ ‖∫ x, test B' b f e m n x *
        ((taper D E (defect e x) ^ j : ℝ) : ℂ) ∂R.dk‖ :=
  normalized_lower_of_control B' b f e (power_control hs hv hψ) hm hb hf ht

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
