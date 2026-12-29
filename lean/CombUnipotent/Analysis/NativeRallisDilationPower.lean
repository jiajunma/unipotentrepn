import CombUnipotent.Analysis.NativeRallisDilationSections
import CombUnipotent.Analysis.NativeRallisDenseGrowth
import CombUnipotent.Analysis.NativeMass

/-! # The cost of lifting compact translates of dilated vectors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}

theorem power_cost (g : R.G) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n : ℕ, ∀ k : R.native.K,
      RadialGrowth.weight R.native.coord (k.val⁻¹ * g^n) ≤ A * B^n := by
  have hc : Continuous fun k : R.native.K ↦ mass (R.native.coord k.val⁻¹) :=
    ((R.native.native.continuous_mass R.sig R.native.matched.fits).comp
      R.native.cover.cont).comp continuous_subtypeVal.inv
  obtain ⟨a,ha⟩ := (isCompact_range hc).bddAbove
  obtain ⟨b,_,hb⟩ := R.mass_triangle
  refine ⟨Real.exp a,Real.exp (b + mass (R.native.coord g)),by positivity,by positivity,?_⟩
  intro n k
  induction n with
  | zero =>
    rw [pow_zero,mul_one,pow_zero,mul_one]
    exact Real.exp_le_exp.mpr (ha ⟨k,rfl⟩)
  | succ n ih =>
    rw [pow_succ,← mul_assoc,pow_succ,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
    rw [RadialGrowth.weight,RadialGrowth.weight,← Real.exp_add,Real.exp_le_exp]
    exact (hb _ _).trans (le_of_eq (by ring))

theorem dilated_cost {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : R.G → X →L[ℂ] X} (ht : Moderate (RadialGrowth.weight R.native.coord) t)
    (x : X) (g : R.G) (w : ℕ → ℂ)
    (hw : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n : ℕ, ‖w n‖ ≤ A * B^n)
    (p : Seminorm ℂ X) (hp : Continuous p) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ ∀ n : ℕ, ∀ k : R.native.K,
      p (w n • t (k.val⁻¹ * g^n) x) ≤ C * r^n := by
  obtain ⟨A,B,hA,hB,h⟩ := hw
  obtain ⟨a,b,ha,hb,hg⟩ := power_cost (R := R) g
  obtain ⟨m,c,hc⟩ := ht x p hp
  refine ⟨A*(|c| * a^m),B*b^m,by positivity,by positivity,fun n k ↦ ?_⟩
  rw [map_smul_eq_mul]
  have hu := (zero_le_one.trans (RadialGrowth.weight_one R.native.coord (k.val⁻¹*g^n)))
  refine (mul_le_mul (h n) (hc _) (apply_nonneg p _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (le_abs_self c) (pow_le_pow_left₀ hu (hg n k) m) (by positivity)
      (abs_nonneg c)) (by positivity : 0 ≤ A*B^n)).trans ?_
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm n m]
  exact le_of_eq (by ring)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
