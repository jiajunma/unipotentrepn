import CombUnipotent.Theory.Howe

/-! # The direction of Howe duality used in the descent in JAMS §5 -/

namespace BMSZ.Theory

/-- Two graph points above the same irreducible target have the same source.
Neither existence of a point nor a multiplicity assertion is part of this condition. -/
def Tower.SourceUnique (T : Tower) : Prop :=
  ∀ {s z u x w y}, T.Corresponds s z u x y → T.Corresponds s z u w y → x = w

end BMSZ.Theory
