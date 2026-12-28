import CombUnipotent.Analysis.CompactVacuum

/-! # The compact character data used by the doubled integral -/

noncomputable section

namespace BMSZ.Analysis.Symplectic.Two.Fock
open RootDensity Heisenberg

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r} {l : ℕ}
  {B : Oscillator (H × G) l} {D : DualPair A X B}

/-- The downstream proofs use compact scalar data. These may come from
a Weyl evolution or from a normalized compact character construction. -/
structure ScalarInput (D : DualPair A X B) : Prop where
  data : Standard A → Standard X → Data D

theorem ScalarInput.ofData (h : Data D) : ScalarInput D := ⟨fun _ _ ↦ h⟩

theorem ScalarInput.ofOscillator (h : OscillatorInput D) : ScalarInput D := ⟨h.data⟩

theorem ScalarInput.normalized (h : ScalarInput D) (p : Standard A) (q : Standard X)
    (ht : Matching S T) : Normalized B p.line q.line :=
  (h.data p q).normalized p q ht p.line q.line

end BMSZ.Analysis.Symplectic.Two.Fock
