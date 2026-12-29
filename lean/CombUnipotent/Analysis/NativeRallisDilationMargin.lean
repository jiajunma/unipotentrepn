import CombUnipotent.Analysis.NativeRallisDilationNear

/-! # A common lower bound and a fourth power in the right half plane -/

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

theorem test_size_of_control (m : ℕ) {n : ℕ} {p : u.frame.native.large} {x y : R.native.K}
    (h : Factors n p x y) :
    ‖test B' b f e m n x‖ = ratio n p ^ t * height e x ^ m *
      ‖f x * B'.compact b y‖ := by
  rw [test_factors B' b f e m h,norm_mul,norm_mul,hψ.size,
    Complex.norm_of_nonneg (pow_nonneg (height_nonneg _ _) _)]

omit hψ in
theorem test_right_of_control (hφ : FixedPhase ψ) (m : ℕ) {n : ℕ} {p : u.frame.native.large} {x y : R.native.K}
    (h : Factors n p x y) (hx : 0 < height e x) (hy : 0 < ((f x * B'.compact b y)^4).re) :
    0 < ((test B' b f e m n x)^4).re := by
  have hh : Fourth ((height e x ^ m : ℝ) : ℂ) :=
    Fourth.real (by rw [Complex.norm_of_nonneg (pow_nonneg hx.le m)])
  rw [test_factors B' b f e m h]
  exact ((hφ.fourth n p).mul hh).right_half
    (mul_ne_zero (dualRatio_ne _ _ _) (Complex.ofReal_ne_zero.mpr (pow_pos hx m).ne')) hy

theorem test_margin_of_control (m : ℕ) (hb : B'.compact b 1 = 1) (hf : f 1 = 1) :
    ∃ a > 0, ∀ᶠ x in 𝓝 (1 : R.native.K), ∀ n,
      a ≤ ‖test B' b f e m n x‖ ∧ 0 < ((test B' b f e m n x)^4).re := by
  obtain ⟨ε,hε,he⟩ := good_near_one
  obtain ⟨η,hη,hy⟩ := small_dual_of_control B' b e hψ.toFixedPhase hb ε hε
  obtain ⟨C,hC,hu⟩ := near_factors e η hη
  obtain ⟨c,hc,hc'⟩ := power_lower hC t
  refine ⟨c * (1/2:ℝ)^m * (1/2), by positivity,?_⟩
  have h : ∀ᶠ x in 𝓝 (1:R.native.K), ‖f x-1‖ < ε :=
    (f.continuous.tendsto' 1 1 hf).eventually (Metric.eventually_nhds_iff.mpr
      ⟨ε,hε,fun z hz ↦ (dist_eq_norm z 1).symm.trans_lt hz⟩)
  filter_upwards [h,hu] with x hx hx'
  intro n
  obtain ⟨p,y,ht⟩ := factors_exist (u := u) n x
  obtain ⟨hl,hr,hy'⟩ := hx'.2 n p y ht
  obtain ⟨hs₁,hs₂⟩ := he _ _ hx (hy y hy')
  refine ⟨?_,test_right_of_control B' b f e hψ.toFixedPhase m ht ((by norm_num : (0:ℝ)<1/2).trans_le hx'.1) hs₂⟩
  rw [test_size_of_control B' b f e hψ m ht]
  have h₁ := hc' _ (ratio_pos n p) hl hr
  have h₂ := hx'.1
  have h₃ := ratio_pos n p
  gcongr

end

variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (hψ : u.frame.native.Natural ψ)

include hs hv hψ

theorem test_size (m : ℕ) {n : ℕ} {p : u.frame.native.large} {x y : R.native.K}
    (h : Factors n p x y) :
    ‖test B' b f e m n x‖ = ratio n p ^ dualPower s xs * height e x ^ m *
      ‖f x * B'.compact b y‖ :=
  test_size_of_control B' b f e (power_control hs hv hψ) m h

omit hs hv in
theorem test_right (m : ℕ) {n : ℕ} {p : u.frame.native.large} {x y : R.native.K}
    (h : Factors n p x y) (hx : 0 < height e x) (hy : 0 < ((f x * B'.compact b y)^4).re) :
    0 < ((test B' b f e m n x)^4).re :=
  test_right_of_control B' b f e (fixed_phase hψ) m h hx hy

theorem test_margin (m : ℕ) (hb : B'.compact b 1 = 1) (hf : f 1 = 1) :
    ∃ a > 0, ∀ᶠ x in 𝓝 (1 : R.native.K), ∀ n,
      a ≤ ‖test B' b f e m n x‖ ∧ 0 < ((test B' b f e m n x)^4).re :=
  test_margin_of_control B' b f e (power_control hs hv hψ) m hb hf

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
