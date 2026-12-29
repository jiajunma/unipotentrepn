import CombUnipotent.Analysis.NativeRallisDilationControl

/-! # The transformed compact point stays near the stabilizer uniformly in the dilation -/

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

theorem unit_control (C η : ℝ) (hη : 0 < η) :
    ∀ᶠ x in 𝓝 (1 : R.native.K), 1/2 ≤ height e x ∧
      C * (2*C) * displacement e x < η := by
  have h₀ : displacement e 1 = 0 :=
    (displacement_zero e 1).mpr (u.frame.native.large.one_mem)
  have h₁ : 1/2 < height e 1 := by rw [height_one]; norm_num
  have h₂ : C * (2*C) * displacement e 1 < η := by rw [h₀,mul_zero]; exact hη
  have h : Continuous (fun x ↦ C * (2*C) * displacement e x) :=
    continuous_const.mul (regularity e).2.1
  filter_upwards [((height_cont e).tendsto 1).eventually (lt_mem_nhds h₁),
    (h.tendsto 1).eventually (gt_mem_nhds h₂)] with x hx hy
  exact ⟨le_of_lt hx,hy⟩

theorem near_factors (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in 𝓝 (1 : R.native.K), 1/2 ≤ height e x ∧
      ∀ (n : ℕ) (p : u.frame.native.large) (y : R.native.K), Factors n p x y →
        1 ≤ C * ratio n p ∧ ratio n p ≤ 2*C ∧ displacement e y < η := by
  obtain ⟨C,hC,hd,_,ht⟩ := bounds e
  refine ⟨C,hC,?_⟩
  have hc : 0 < C := by linarith
  filter_upwards [unit_control e C η hη] with x hx
  refine ⟨hx.1,fun n p y h ↦ ?_⟩
  obtain ⟨hl,hu⟩ := ht n p x y h
  have hp := ratio_pos n p
  have hy : ratio n p * height e x ≤ C := by rw [← height_move e h]; exact hd y
  have hr : ratio n p ≤ 2*C := by nlinarith [hx.1]
  refine ⟨hl,hr,hu.trans_lt (lt_of_le_of_lt ?_ hx.2)⟩
  have h₀ := (regularity e).2.2.1 x
  have h₁ : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (1/2:ℝ)^n * C * ratio n p * displacement e x
    _ ≤ 1 * C * (2*C) * displacement e x := by gcongr
    _ = _ := by rw [one_mul]

section
omit [DecidableEq ι] in
theorem small_dual_of_control (hψ : FixedPhase ψ) (hb : B'.compact b 1 = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ y, displacement e y < η → ‖(B'.compact b y)^4-1‖ < ε := by
  apply small_set (regularity e).2.1 (regularity e).2.2.1
  intro y hy
  let m : wall u := ⟨y,(displacement_zero e y).mp hy⟩
  have he : (B'.compact b y)^4 = 1 := hψ.on_wall B' hb m
  have hc : Continuous (fun y ↦ ‖(B'.compact b y)^4-1‖) := by fun_prop
  exact (hc.tendsto y).eventually (gt_mem_nhds (by simpa [he] using hε))

end

omit [DecidableEq ι] in
theorem small_dual (hψ : u.frame.native.Natural ψ) (hb : B'.compact b 1 = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ y, displacement e y < η → ‖(B'.compact b y)^4-1‖ < ε :=
  small_dual_of_control B' b e (fixed_phase hψ) hb ε hε

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
