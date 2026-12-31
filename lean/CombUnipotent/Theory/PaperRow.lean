import CombUnipotent.Theory.PaperRepresentatives
import CombUnipotent.Theory.TypeAPacketLinearTable
import CombUnipotent.Theory.TypeAPacketLocal

/-! # Inputs for the count and unitarity on isomorphism classes of (2.2) -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket GoodUnitary.Fair
open UnitaryLift TypeA

namespace Paper

/-- The ten real forms of Table 2.1. The row fixes a group, the
operator condition on its smooth irreducible actions and the
combinatorial count. Each input concerns the ordinary representation
theory or a specific comparison, before passing to isomorphism classes. -/
inductive Row (D : LocalData) :
    {G : Type} → [Group G] → (Action G → Prop) → ℕ → Prop where
  | linear {L : A.Linear} {F : Linear.Family L} (B : Linear.Segments F)
      (f : L.model.Filtration) (d : L.model.FamiliesA) (c : L.Cartans) :
      Row D (F.frame.Special (plain _) L.rows) (Nat.card (Linear.Paint L))
  | unitary {C : UnitaryFamily} {cv : Bool} {pq : Signs}
      {xs : DualPart} {hs : xs.SortedGE} {P : A.Unitary hs cv pq}
      {E : C.Place P} {F : GoodUnitary.Fair.Derived} (k : UnitaryFamily.AtSignature E F)
      (v : Vogan F) (c : E.Counting)
      (a : (C.frame (cv,pq)).Atlas (C.M.rep (cv,pq)))
      (d : (C.frame (cv,pq)).Differentiated) :
      Row D ((C.frame (cv,pq)).Special (C.deck (cv,pq)) xs)
        (unitaryCount cv xs pq)
  | other [Fact (LocalData.CharacterActionOn D)] [Fact (LocalData.PrimitiveOn D)]
      [Fact (LocalData.CliffordOn D)] {T : Tower} {S : Stage} {C : Charts T} {s : Kind} {z : Signs}
      {u : Position C S s z} {h : DualOrbit S.rows (root s)}
      {P : Central.Parameters D S} {H : Type} [Group H] {B : P.F.Action H}
      {K : TwoSidedIdeal S.R} {cw : Set (Action (T.G s z))}
      (chart : P.Chart B u) (A : P.Action) (r : u.Differentiated)
      (g : ConstructionModel D C) (m : ParabolicInput D C h z)
      (hk : Maximal (B.Admissible P.χ) K) (a : Atlas T s z cw) :
      Row D (Special u cw K) (Construction.count S.rows s z)

end Paper

end BMSZ.Theory
