import CombUnipotent.Analysis.IntegralMomentMinor

/-! # Powers of the linear operator of multiplication
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M]
    [Module (Poly V) M] [Module ℂ M]

theorem symbol_power (p : Poly V) (T : Module.End ℂ M) (h : ∀ x, T x = p • x)
    (n : ℕ) (x : M) :
  (T ^ n) x = p ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change T ((T ^ n) x) = (p * p ^ n) • x
    rw [ih, h, mul_smul]

end BMSZ.AC.Rees
