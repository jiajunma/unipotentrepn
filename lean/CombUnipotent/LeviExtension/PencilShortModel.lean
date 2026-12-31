import CombUnipotent.LeviExtension.PencilShortAmbient
import CombUnipotent.LeviExtension.PencilShortRank
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.Orbit.Eigenflag.CartanCount

/-! # The short pencil vectors exist at position zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Eigenflag Levi SYD BMSZ.Analysis ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {s : Kind} {k : ℕ} {E : SYD} {D : ILS}

/-- The short pencil vectors exist at position zero. -/
theorem pencil_short_model (hr : RowType Q s 0) (hp : Permitted s k E) (ht : T ∈ Q.p) (hf : Fits Q T D) (he : exceptional (orthogonal s) k (cols E) = true) (hj : position (cols E) k = 0) (hs : value D.unmark 0 = eqPair 1) :
    ∃ u v : V, T u = 0 ∧ T v = 0 ∧ Q.S u = v ∧ Q.B u u = 0 ∧ Q.B v v = 0 ∧ Q.B u v = 1 := by
  obtain ⟨heps, hd⟩ := pencil_short_ambient hr hp he hj
  obtain ⟨hp0, hn0⟩ := pencil_short_rank hf hs
  exact pencil_short_split heps hd ht hp0 hn0

end BMSZ.Theory.LeviExtension.Effective
