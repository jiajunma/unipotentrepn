import CombUnipotent.Howe.SymbolTests
import CombUnipotent.Howe.SymbolInterpolation

/-!
# Extending polynomial tests from Cartan directions to the entire dual

The induction replaces one Cartan factor at a time. Differentiating
the already arbitrary factors stays in the preceding induction step.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module LieAlgebra
open scoped Classical

namespace LieData
variable {D : LieData} (z : Subalgebra.center ℂ D.U) (d : ℕ)

theorem orbit_factor (f g : Dual ℂ D.L) (k n : ℕ)
    (h : ∀ u : Dual ℂ D.L,
      (⇑u : D.L → ℂ)^k * (⇑g : D.L → ℂ)^(n+1) ∈ D.killedSymbols z d) (y : D.L) :
    (⇑f : D.L → ℂ)^k * ((⇑g : D.L → ℂ)^n * ⇑(g.comp (ad ℂ D.L y))) ∈
      D.killedSymbols z d := by
  have he := D.killedSymbols_powers z d f g k n y (h f)
  have hu : (k:ℂ) • ((⇑f : D.L → ℂ)^(k-1) * ⇑(f.comp (ad ℂ D.L y)) *
      (⇑g : D.L → ℂ)^(n+1)) ∈ D.killedSymbols z d := by
    cases k with
    | zero => rw [Nat.cast_zero,zero_smul]; exact Submodule.zero_mem _
    | succ k =>
      apply Submodule.smul_mem
      rw [Nat.add_sub_cancel,mul_comm _ ((⇑g : D.L → ℂ)^(n+1))]
      refine Powers.factor_mem _ _ _ _ _ (fun j ↦ ?_)
      rw [mul_comm]
      exact h (f + j • f.comp (ad ℂ D.L y))
  have hn : ((n+1:ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact ((D.killedSymbols z d).smul_mem_iff hn).mp
    (((D.killedSymbols z d).add_mem_iff_right hu).mp he)

end LieData
namespace Flag.Roots
variable {D : LieData} {B : Flag D} (R : B.Roots)
  (z : Subalgebra.center ℂ D.U) (d : ℕ)

def mixedTest (f g : Dual ℂ D.L) (k n : ℕ) : Dual ℂ D.L →ₗ[ℂ] (D.L → ℂ) where
  toFun u := (⇑f : D.L → ℂ)^k * ((⇑g : D.L → ℂ)^n * ⇑u)
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c u := by ext x; simp [mul_left_comm]

theorem extend_symbols
    (h : ∀ ν : B.Weight, (⇑(R.cartanForms ν) : D.L → ℂ)^d ∈ D.killedSymbols z d)
    (k n : ℕ) (e : k + n = d) (f : Dual ℂ D.L) (μ : B.Weight) :
    (⇑f : D.L → ℂ)^k * (⇑(R.cartanForms μ) : D.L → ℂ)^n ∈ D.killedSymbols z d := by
  induction k generalizing n f μ with
  | zero =>
    simp only [pow_zero,one_mul]
    exact (show n = d by omega).symm ▸ h μ
  | succ k ih =>
    have ek : k + (n+1) = d := by omega
    apply R.regular_interpolation
    intro ν hr
    let U := (D.killedSymbols z d).comap (mixedTest f (R.cartanForms ν) k n)
    have hu : U = ⊤ := by
      apply R.regular_spans ν hr
      · intro ν'
        refine Powers.factor_mem (D.killedSymbols z d) (⇑(R.cartanForms ν) : D.L → ℂ)
          (⇑(R.cartanForms ν') : D.L → ℂ) (⇑f ^ k) n (fun j ↦ ?_)
        have a := ih (n+1) ek f (ν + j • ν')
        rw [map_add,map_nsmul] at a
        exact a
      intro y
      exact D.orbit_factor z d f (R.cartanForms ν) k n (fun u ↦ ih _ ek u ν) y
    have hf : f ∈ U := by rw [hu]; trivial
    rw [pow_succ,mul_assoc,mul_comm (⇑f : D.L → ℂ)]
    exact hf

theorem all_symbols
    (h : ∀ ν : B.Weight, (⇑(R.cartanForms ν) : D.L → ℂ)^d ∈ D.killedSymbols z d)
    (f : Dual ℂ D.L) : (⇑f : D.L → ℂ)^d ∈ D.killedSymbols z d := by
  simpa using R.extend_symbols z d h d 0 rfl f 0

end Flag.Roots
end BMSZ.Counting.Continuation.AV
