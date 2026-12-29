import CombUnipotent.Analysis.NativeRallisReductiveTrace
import CombUnipotent.Analysis.NativeRallisReductiveFrame
import CombUnipotent.Howe.TraceNilpotent
import CombUnipotent.Howe.OrderedMatrix

/-! # The dual frame and the central trace symbols -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open LinearMap Finset BMSZ.Howe.Scale
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (c : Frame V n)

namespace Frame

theorem dual_apply (i : Fin n) (X : c.lie) :
    realTrace c.lie (c.axisDual i) X = c.a.repr X i :=
  trace_coordinates c.a _ _ c.biorthogonal i X

theorem basis_forward (X : c.lie) :
    ∑ i, realTrace c.lie (c.axisDual i) X • c.a i = X := by
  simp only [dual_apply,c.a.sum_repr]

theorem basis_backward (X : c.lie) :
    ∑ i, realTrace c.lie (c.a i) X • c.axisDual i = X :=
  trace_backward c.a _ _ c.dual_apply (realTrace_symm _) X

def raised (ξ : Box n) : c.lie := ∑ i, ξ i • c.axisDual i

theorem raised_pair (ξ : Box n) (X : c.lie) :
    realTrace c.lie (c.raised ξ) X = ∑ j, ξ j * c.a.repr X j := by
  simp only [raised,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,c.dual_apply]

theorem raised_val (ξ : Box n) :
    (c.raised ξ).val = ∑ i, (ξ i : ℂ) • (c.axisDual i).val := by
  simp [raised,Complex.coe_smul]

def symbol (ξ : Box n) (z : ℂ) (m : ℕ) : ℂ :=
  traceWords (fun i ↦ (c.axisDual i).val) (fun i ↦ z * ξ i) m 1

theorem symbol_eq (ξ : Box n) (z : ℂ) (m : ℕ) :
    c.symbol ξ z m = z ^ m * trace ℂ V ((c.raised ξ).val ^ m) := by
  rw [symbol,trace_symbol,one_mul,raised_val]
  simp only [← smul_smul,← Finset.smul_sum,smul_pow,map_smul,smul_eq_mul]

theorem common_zeros (ξ : Box n) {z : ℂ} (hz : z ≠ 0) :
    (∀ m : ℕ, 0 < m → m ≤ Module.finrank ℂ V → c.symbol ξ z m = 0) ↔
      IsNilpotent (c.raised ξ).val := by
  rw [← zeroTraces_iff]
  simp only [symbol_eq,mul_eq_zero,pow_ne_zero _ hz,false_or,zeroTraces]

end Frame

end BMSZ.Analysis.OpenCell.Reductive
