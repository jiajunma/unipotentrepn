import CombUnipotent.LeviExtension.VectorMean

/-! # Evaluating the sample expansion gives the required scalar products -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]

/-- Evaluating the sample expansion gives the required scalar products. -/
theorem window_sample_entry (x : K → Dual ℂ W) (n : ℕ) (a : Fin n → K)
    (l : Fin n → Dual ℂ (Dual ℂ W)) (hx : ∀ g, x g = ∑ i, l i (x g) • x (a i))
    (f : W) (g : K) :
    x g f = ∑ i, x (a i) f * l i (x g) := by
  calc
    x g f = (∑ i, l i (x g) • x (a i)) f :=
      congrArg (fun u : Dual ℂ W => u f) (hx g)
    _ = ∑ i, l i (x g) * x (a i) f := by
      simp [LinearMap.sum_apply, smul_eq_mul]
    _ = ∑ i, x (a i) f * l i (x g) := by
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end BMSZ.Theory.LeviExtension.CompactBase
