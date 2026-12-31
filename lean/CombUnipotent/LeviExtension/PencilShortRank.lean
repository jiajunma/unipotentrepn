import CombUnipotent.Orbit.Eigenflag.CartanCount

/-! # Positive kernel-piece ranks at both signs -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Eigenflag Levi SYD BMSZ.Analysis ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {s : Kind} {k : ℕ} {E : SYD} {D : ILS}

/-- Positive kernel-piece ranks at both signs. -/
theorem pencil_short_rank (hf : Fits Q T D) (hs : value D.unmark 0 = eqPair 1) : 0 < finrank ℂ (Q.kernelEndPiece T 0 1) ∧ 0 < finrank ℂ (Q.kernelEndPiece T 0 (-1)) := by
  have hsplit := (split_sign_iff hf 0).mpr hs
  have hpair : (finrank ℂ (Q.kernelEndPiece T 0 1), finrank ℂ (Q.kernelEndPiece T 0 (-1))) = (1, 1) := hsplit
  have hpos1 : finrank ℂ (Q.kernelEndPiece T 0 1) = 1 := congrArg Prod.fst hpair
  have hneg1 : finrank ℂ (Q.kernelEndPiece T 0 (-1)) = 1 := congrArg Prod.snd hpair
  constructor
  · rw [hpos1]
    exact zero_lt_one
  · rw [hneg1]
    exact zero_lt_one

end BMSZ.Theory.LeviExtension.Effective
