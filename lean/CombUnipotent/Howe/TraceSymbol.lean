import CombUnipotent.Howe.TraceNilpotent

/-!
# The common real zeros of the ordered symbols

Keep the scalar used in the Fourier convention arbitrary. Only
the first dim V positive degrees are needed.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.RootDensity ClassicalSpace
open LinearMap Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {ι : Type} [Fintype ι]

variable (R) (a : Module.Basis ι ℝ (real C))

def raised (ξ : ι → ℝ) : real C :=
  ∑ i, ξ i • dualAxis R a i

theorem raised_axis (ξ : ι → ℝ) (i : ι) :
    tracePair R (raised R a ξ) (a i) = ξ i := by
  change traceForm C R _ _ = _
  rw [raised,map_sum,LinearMap.sum_apply]
  have eval (j : ι) : traceForm C R (dualAxis R a j) (a i) = if j = i then 1 else 0 := by
    change tracePair R _ _ = _
    rw [dual_apply]
    simp [Finsupp.single_apply]
  simp [LinearMap.smul_apply,eval]

theorem raised_dual (ξ : Module.Dual ℝ (real C)) :
    raised R a (fun i ↦ ξ (a i)) = (traceEquiv C R).symm ξ := by
  apply (traceEquiv C R).injective
  rw [LinearEquiv.apply_symm_apply]
  exact a.ext fun i ↦ raised_axis R a _ i

theorem raised_val (ξ : ι → ℝ) :
    (raised R a ξ).val = ∑ i, (ξ i : ℂ) • (dualAxis R a i).val := by
  simp [raised,Complex.coe_smul]

def symbol (ξ : ι → ℝ) (c : ℂ) (m : ℕ) : ℂ :=
  traceWords (fun i ↦ (dualAxis R a i).val) (fun i ↦ c * ξ i) m 1

theorem symbol_eq (ξ : ι → ℝ) (c : ℂ) (m : ℕ) :
    symbol R a ξ c m = c ^ m * trace ℂ V ((raised R a ξ).val ^ m) := by
  rw [symbol,trace_symbol,one_mul,raised_val]
  simp only [← smul_smul,← Finset.smul_sum,smul_pow,map_smul,smul_eq_mul]

theorem common_zeros (ξ : ι → ℝ) {c : ℂ} (hc : c ≠ 0) :
    (∀ m : ℕ, 0 < m → m ≤ Module.finrank ℂ V → symbol R a ξ c m = 0) ↔
      IsNilpotent (raised R a ξ).val := by
  rw [← zeroTraces_iff]
  simp only [symbol_eq,mul_eq_zero,pow_ne_zero _ hc,false_or,zeroTraces]

end BMSZ.Howe.Scale
