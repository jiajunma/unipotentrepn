import CombUnipotent.Analysis.NativeRallisDilationStack
import CombUnipotent.Analysis.NativeRallisDilationOperator

/-! # The normalized parabolic blocks stay in a compact set -/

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

def compress (z : R.native.K × R.native.K × Set.Icc (0:ℝ) 1) :=
  top e z.2.1.val⁻¹ * top e z.1.val +
    R.space.d • (bottom e z.2.1.val⁻¹ * ((z.2.2.val : ℂ) • bottom e z.1.val))

theorem compress_cont : Continuous (compress e) := by
  have ha := (top_cont e).comp (continuous_inv (G := R.native.K))
  have hb := (bottom_cont e).comp (continuous_inv (G := R.native.K))
  exact ((ha.comp continuous_snd.fst).mul ((top_cont e).comp continuous_fst)).add
    ((continuous_const (y := R.space.d)).smul ((hb.comp continuous_snd.fst).mul
      ((Complex.continuous_ofReal.comp
        (continuous_subtypeVal.comp continuous_snd.snd)).smul
        ((bottom_cont e).comp continuous_fst))))

def amount (n : ℕ) : Set.Icc (0:ℝ) 1 :=
  ⟨((2:ℝ)^n)⁻¹ ^ 2,by positivity, pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))⟩

theorem compressed {n : ℕ} {p : u.frame.native.large} {x y : R.native.K}
    (h : Factors n p x y) : middle e n p = compress e (x,y,amount n) := by
  have he := congrArg (· * middle e n p) (left_inverse e y)
  rw [one_mul,add_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    (blocks e h).1,(blocks e h).2] at he
  unfold compress amount
  simp only [Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact he.symm

theorem compact_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (p : u.frame.native.large) (x y : R.native.K),
      Factors n p x y → ‖(middle e n p).det‖ ≤ C ∧ ‖lin (middle e n p).adjugate‖ ≤ C := by
  have hc := compress_cont e
  obtain ⟨b,hb⟩ := (isCompact_range hc.matrix_det.norm).bddAbove
  obtain ⟨d,hd⟩ := (isCompact_range (lin_cont.comp hc.matrix_adjugate).norm).bddAbove
  refine ⟨max 1 (max b d),le_max_left _ _,fun n p x y h ↦ ?_⟩
  rw [compressed e h]
  exact ⟨(hb ⟨(x,y,amount n),rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hd ⟨(x,y,amount n),rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
