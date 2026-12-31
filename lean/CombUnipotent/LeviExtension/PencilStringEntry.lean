import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # One pencil difference reduces by exponent arithmetic and linearity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (X Y : End ℂ V) (v : V)

/-- One pencil difference reduces by exponent arithmetic and linearity. -/
theorem pencil_string_entry (m : ℕ) (hm : m ≤ n) : (X ^ (n+1-m)) ((Y ^ m) v) - (X ^ (n+1-(m+1))) ((Y ^ (m+1)) v) = (X ^ (n-m)) ((X - Y) ((Y ^ m) v)) := by
  have h₁ : n + 1 - m = (n - m) + 1 := by omega
  have h₂ : n + 1 - (m + 1) = n - m := by omega
  rw [h₁, h₂, pow_succ X (n - m), pow_succ' Y m]
  simp [Module.End.mul_apply, map_sub]

end BMSZ.Theory.LeviExtension.Effective
