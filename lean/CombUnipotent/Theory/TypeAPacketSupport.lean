import CombUnipotent.Theory.TypeAPacketMain

/-! # The exact signature range for actual unitary representations -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift InducedUnitary GoodUnitary

namespace UnitaryFamily
variable {C : UnitaryFamily} {xs g b : DualPart} {hs : xs.SortedGE}
  {cv : Bool} {pq : Signs} {P : A.Unitary hs cv pq}
  {E : C.Place P} {s : Split xs (required cv xs) g b}

namespace Place.Counting
variable (c : E.Counting)
include c

theorem positive :
    Nonempty (C.data.Packet (cv,pq) xs) ↔ 0 < unitaryCount cv xs pq := by
  rw [← E.count c.filtration c.families c.cartans,Nat.card_pos_iff]
  exact ⟨fun h ↦ ⟨h,@Finite.of_fintype _ E.problem.model.irreds⟩,And.left⟩

theorem support :
    Nonempty (C.Packet (cv,pq) xs) ↔ Paired xs (required cv xs) ∧
      (halfOther xs (required cv xs)).sum +
        DualPart.Iteration.evenRowSum (parityRows xs (required cv xs)) ≤ min pq.1 pq.2 := by
  rw [(C.classes (cv,pq) xs).nonempty_congr,c.positive]
  apply (unitaryCount_positive_iff hs cv pq).trans
  exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,P.size,h.2⟩⟩

theorem split_support (s : Split xs (required cv xs) g b) :
    Nonempty (C.Packet (cv,pq) xs) ↔
      b.sum + DualPart.Iteration.evenRowSum g ≤ min pq.1 pq.2 := by
  rw [(C.classes (cv,pq) xs).nonempty_congr,c.positive,unitaryCount_positive hs s]
  exact ⟨And.right,fun h ↦ ⟨P.size,h⟩⟩

theorem odd_empty (hc : cv = true) (ho : xs.sum % 2 = 1) :
    IsEmpty (C.Packet (cv,pq) xs) := by
  subst cv
  exact ⟨fun x ↦ cover_odd hs ho (c.support.mp ⟨x⟩).1⟩

theorem exists_action (a : (C.frame (cv,pq)).Atlas (C.M.rep (cv,pq)))
    (d : (C.frame (cv,pq)).Differentiated) :
    (∃ X : Action (C.M.G (cv,pq)), (C.frame (cv,pq)).Special (C.deck (cv,pq)) xs X) ↔
      Paired xs (required cv xs) ∧
        (halfOther xs (required cv xs)).sum +
          DualPart.Iteration.evenRowSum (parityRows xs (required cv xs)) ≤ min pq.1 pq.2 := by
  rw [← c.support]
  constructor
  · rintro ⟨X,hX⟩
    obtain ⟨x,_⟩ := a.realizes d hX
    exact ⟨x⟩
  · rintro ⟨x⟩
    exact ⟨_,x.property⟩

end Place.Counting
end UnitaryFamily

end BMSZ.Theory.TypeAPacket
