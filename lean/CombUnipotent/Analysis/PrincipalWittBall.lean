import CombUnipotent.Analysis.PrincipalWittHC
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Radial integration of nonnegative functions in Euclidean coordinates

The constant is fixed by the volume of the unit ball. Comparing
cumulative measures avoids any smoothness assumption on the test.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Pointwise

variable {d : ℕ}

def sqLen (x : Coord d) : ℝ := ∑ i, x i ^ 2
def len (x : Coord d) := √(sqLen x)
def ball (d : ℕ) (r : ℝ) := {x : Coord d | len x ≤ r}

theorem sqLen_nonneg (x : Coord d) : 0 ≤ sqLen x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem len_cont : Continuous (len (d := d)) := by unfold len sqLen; fun_prop

theorem len_sq (x : Coord d) : len x ^ 2 = sqLen x := sq_sqrt (sqLen_nonneg _)

theorem len_smul {r : ℝ} (hr : 0 ≤ r) (x : Coord d) : len (r • x) = r * len x := by
  simp only [len,sqLen,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg r),sqrt_sq hr]

theorem len_zero {x : Coord d} (h : len x ≤ 0) : x = 0 := by
  have hz : len x = 0 := le_antisymm h (sqrt_nonneg _)
  funext i
  have h' : x i ^ 2 ≤ sqLen x :=
    Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← len_sq,hz] at h'
  change x i = 0
  nlinarith

theorem ball_compact (d : ℕ) : IsCompact (ball d 1) := by
  refine isCompact_Icc.of_isClosed_subset
    (s := Icc (fun _ : Fin d ↦ (-1:ℝ)) (fun _ : Fin d ↦ (1:ℝ)))
    (isClosed_le len_cont continuous_const) ?_
  intro x hx
  change len x ≤ 1 at hx
  have h (i : Fin d) : -1 ≤ x i ∧ x i ≤ 1 := by
    have h' : x i ^ 2 ≤ sqLen x :=
      Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hp : 0 ≤ len x := sqrt_nonneg _
    rw [← len_sq] at h'
    constructor <;> nlinarith
  exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩

theorem ball_pos (d : ℕ) : 0 < volume (ball d 1) := by
  have h : IsOpen {x : Coord d | len x < 1} := isOpen_lt len_cont continuous_const
  have hn : ({x : Coord d | len x < 1} : Set _).Nonempty := ⟨0,by simp [len,sqLen]⟩
  exact (h.measure_pos volume hn).trans_le (measure_mono fun x hx ↦ show len x ≤ 1 from (show len x < 1 from hx).le)

theorem ball_scale (d : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ball d r = r • ball d 1 := by
  ext x
  constructor
  · intro h
    change len x ≤ r at h
    rcases hr.eq_or_lt with he | he
    · subst r
      exact ⟨0,by simp [ball,len,sqLen],by simp [len_zero h]⟩
    · refine ⟨r⁻¹ • x,?_,smul_inv_smul₀ he.ne' _⟩
      change len (r⁻¹ • x) ≤ 1
      rw [len_smul (inv_nonneg.mpr he.le),inv_mul_le_iff₀ he,mul_one]
      exact h
  · rintro ⟨y,hy,rfl⟩
    change len (r • y) ≤ r
    rw [len_smul hr]
    exact mul_le_of_le_one_right hr hy

theorem ball_volume (d : ℕ) [NeZero d] (r : ℝ) (hr : 0 ≤ r) :
    volume (ball d r) = ENNReal.ofReal (r^d) * volume (ball d 1) := by
  rw [ball_scale d r hr,Measure.addHaar_smul]
  simp [Coord,abs_of_nonneg (pow_nonneg hr _)]

theorem ext_cdf (μ ν : Measure ℝ) (hμ : ∀ a, μ (Iic a) ≠ ∞)
    (h : ∀ a, μ (Iic a) = ν (Iic a)) : μ = ν := by
  apply Measure.ext_of_Ioc'
  · intro a b _
    exact ne_top_of_le_ne_top (hμ b) (measure_mono Ioc_subset_Iic_self)
  intro a b hab
  rw [← Iic_sdiff_Iic,measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hμ a),
    measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (by rw [← h]; exact hμ a),
    h a,h b]

end BMSZ.Analysis.Principal.Model.Polar
