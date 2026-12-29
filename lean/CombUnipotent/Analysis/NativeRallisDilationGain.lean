import CombUnipotent.Analysis.NativeRallisDilationCompress

/-! # Uniform contraction with loss of one determinant factor -/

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

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

theorem decay (n : ℕ) : ‖((2:ℂ)^n)⁻¹ ^ 2‖ ≤ (1/2:ℝ)^n := by
  rw [norm_pow,norm_inv,norm_pow,Complex.norm_ofNat,one_div,inv_pow (2:ℝ) n,pow_two]
  have h : ((2:ℝ)^n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹)

theorem contraction :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (p : u.frame.native.large) (x y : R.native.K),
      Factors n p x y → 1 ≤ C * ratio n p ∧
        displacement e y ≤ (1/2:ℝ)^n * C * ratio n p * displacement e x := by
  obtain ⟨C,hC,hb⟩ := compact_bounds e
  refine ⟨C,hC,fun n p x y h ↦ ?_⟩
  have hp := ratio_pos n p
  obtain ⟨hd,hl⟩ := hb n p x y h
  refine ⟨(middle_det e n p).symm.le.trans (mul_le_mul_of_nonneg_right hd hp.le),?_⟩
  rw [displacement_eq,displacement_eq]
  let M := middle e n p
  let D := ‖lin (bottom e x.val)‖
  have hD : 0 ≤ D := norm_nonneg _
  have h₁ := adjugate_estimate _ _ _ _ (blocks e h).2
  calc ‖lin (bottom e y.val)‖
    _ = ‖M.det‖ * ‖lin (bottom e y.val)‖ * ratio n p := by
      rw [mul_right_comm, middle_det, one_mul]
    _ ≤ (1/2:ℝ)^n * (D*C) * ratio n p := by
      exact mul_le_mul_of_nonneg_right (h₁.trans
        (mul_le_mul (decay n) (mul_le_mul_of_nonneg_left hl hD) (by positivity)
          (by positivity))) hp.le
    _ = _ := by unfold D; ring

theorem bounds :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ x, height e x ≤ C) ∧ (∀ x, displacement e x ≤ C) ∧
      ∀ (n : ℕ) (p : u.frame.native.large) (x y : R.native.K), Factors n p x y →
        1 ≤ C * ratio n p ∧
          displacement e y ≤ (1/2:ℝ)^n * C * ratio n p * displacement e x := by
  obtain ⟨a,ha⟩ := (isCompact_range (height_cont e)).bddAbove
  obtain ⟨b,hb⟩ := (isCompact_range (regularity e).2.1).bddAbove
  obtain ⟨c,hc,ht⟩ := contraction e
  let C := max c (max a b)
  have hC : c ≤ C := le_max_left _ _
  refine ⟨C,hc.trans hC,fun x ↦ (ha ⟨x,rfl⟩).trans ((le_max_left _ _).trans
    (le_max_right _ _)),fun x ↦ (hb ⟨x,rfl⟩).trans ((le_max_right _ _).trans
    (le_max_right _ _)),fun n p x y h ↦ ?_⟩
  have hp := ratio_pos n p
  obtain ⟨h₁,h₂⟩ := ht n p x y h
  have hx := (regularity e).2.2.1 x
  exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr)⟩

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
