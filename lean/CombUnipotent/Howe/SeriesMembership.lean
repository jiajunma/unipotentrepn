import CombUnipotent.Theory.GoodCoinvariantLength

/-! # A representative series in any category containing its terms -/

namespace BMSZ.Theory.GoodCoinvariant.Length
open BMSZ BMSZ.Theory BMSZ.Theory.GoodCoinvariant

/-- Forget the labels, retaining the same three actions and both maps at each step. -/
theorem of_series {C : GoodCoinvariant.Category} {ι : Type} {P : ι → Action C.G} {I : Set ι}
    {x : ι} (member : ∀ i ∈ I, P i ∈ C.cw) (h : UnitaryLift.Series P I x) :
  GoodCoinvariant.Length C (P x) := by
  induction h with
  | zero hz =>
      exact .zero hz
  | step hu hx hy e s tail ih =>
      exact .step (member _ hu) (member _ hx) (member _ hy) e s ih

end BMSZ.Theory.GoodCoinvariant.Length
