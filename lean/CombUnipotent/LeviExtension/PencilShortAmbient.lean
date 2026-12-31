import CombUnipotent.Orbit.Eigenflag.CartanCount

/-! # Specialize the multiplier identity at position zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Eigenflag Levi SYD BMSZ.Analysis ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {s : Kind} {k : ℕ} {E : SYD} {D : ILS}

/-- Specialize the multiplier identity at position zero. -/
theorem pencil_short_ambient (hr : RowType Q s 0) (hp : Permitted s k E) (he : exceptional (orthogonal s) k (cols E) = true) (hj : position (cols E) k = 0) : Q.ε = 1 ∧ Q.d = 1 := by
  have h : Q.ε * (-1) ^ position (cols E) k = 1 ∧ Q.d * (-1) ^ position (cols E) k = 1 :=
    exceptional_multipliers hr hp he
  rw [hj] at h
  simpa using h

end BMSZ.Theory.LeviExtension.Effective
