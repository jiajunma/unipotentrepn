import CombUnipotent.Analysis.IntegralMarkWitness

/-! # Specializing at exponent zero gives the required witness -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {a : ℂ}

/-- Specializing at exponent zero gives the required witness. -/
theorem pencil_short_witness (he : Q.ε = 1) (hd : Q.d = 1) (ht : T ∈ Q.p) (ha : a * a = 1) (hm : 0 < finrank ℂ (Q.kernelEndPiece T 0 a)) :
    ∃ x : V, T x = 0 ∧ Q.S x = a • x ∧ Q.B x x ≠ 0 := by
  obtain ⟨v, hvT, hvS, hvB⟩ :=
    primitive_witness (C := Q) (e := T) (b := a) (m := 0)
      (by simpa using hd) (by simpa using he) ht ha hm
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa using hvT
  · simpa using hvS
  · simpa [Module.End.one_apply] using hvB

end BMSZ.Theory.LeviExtension.Effective
