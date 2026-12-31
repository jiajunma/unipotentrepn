import CombUnipotent.Orbit.OrthogonalFamily

/-! # Powers of sumMap act coordinatewise -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {ι : Type} {U W V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Powers of sumMap act coordinatewise. -/
theorem pencil_witt_entry (N : ∀ i, End ℂ (W i)) (n : ℕ) (x : ∀ i, W i) (i : ι) :
    (sumMap N ^ n) x i = (N i ^ n) (x i) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ' (sumMap N) n, pow_succ' (N i) n,
        Module.End.mul_apply, Module.End.mul_apply]
      change N i ((sumMap N ^ n) x i) = N i ((N i ^ n) (x i))
      rw [ih]

end BMSZ.Theory.LeviExtension.Effective
