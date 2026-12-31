import CombUnipotent.LeviExtension.PencilShortWitness
import CombUnipotent.LeviExtension.PencilShortScaling
import CombUnipotent.Analysis.IntegralMarkWitness

/-! # Scaling a primitive witness gives the prescribed pairing -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {a : ℂ}

/-- Scaling a primitive witness gives the prescribed pairing. -/
theorem pencil_short_basis (he : Q.ε = 1) (hd : Q.d = 1) (ht : T ∈ Q.p) (ha : a*a = 1) (hm : 0 < finrank ℂ (Q.kernelEndPiece T 0 a)) (c : ℂ) : ∃ x : V, T x = 0 ∧ Q.S x = a • x ∧ Q.B x x = c := by
  obtain ⟨x, hx, hs, hb⟩ :=
    pencil_short_witness (Q := Q) (T := T) (a := a) he hd ht ha hm
  exact pencil_short_scaling (Q := Q) (T := T) (a := a) x hx hs hb c

end BMSZ.Theory.LeviExtension.Effective
