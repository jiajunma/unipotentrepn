import CombUnipotent.Construction.Clifford

/-! # The relevant part of Clifford theory for a pair of packets -/

namespace BMSZ.Theory

/-- Packets for a group and its normal subgroup of index two, closed
under restriction and induction of constituents. The operations are
tensoring by the nontrivial quotient character and odd conjugation. -/
structure IndexTwo where
  full : Type
  sub : Type
  lies : full → sub → Prop
  det : full → full
  conj : sub → sub

namespace IndexTwo
variable (P : IndexTwo)

/-- The constituent statement, without any assertion that the action
of the determinant character is free. -/
structure CliffordTheory : Prop where
  below : ∀ x, ∃ y, P.lies x y
  above : ∀ y, ∃ x, P.lies x y
  restriction : ∀ {x y}, P.lies x y → ∀ z, P.lies x z ↔ z = y ∨ z = P.conj y
  induction : ∀ {x y}, P.lies x y → ∀ w, P.lies w y ↔ w = x ∨ w = P.det x
  split : ∀ {x y}, P.lies x y → (P.det x = x ↔ P.conj y ≠ y)

def constituents (h : P.CliffordTheory) : Construction.Clifford P.full P.sub :=
  ⟨P.lies,P.det,P.conj,h.below,h.above,h.restriction,h.induction,h.split⟩

end IndexTwo
end BMSZ.Theory
