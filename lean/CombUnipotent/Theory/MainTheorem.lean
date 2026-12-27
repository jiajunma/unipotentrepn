import CombUnipotent.Theory.FullPacket
import CombUnipotent.Theory.GoodUnitaryDirect

/-! # Construction and Unitarity, Theorem 2.1 with the counting conclusions -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open TypeA UnitaryLift

/-- A packet with one fixed continuous representative of each class. -/
structure UnipotentPacket where
  G : Type
  [group : Group G]
  U : Type
  rep : U → Action G

attribute [instance] UnipotentPacket.group

namespace UnipotentPacket

def generalLinear {L : A.Linear} (F : GLUnitary.Family L) : UnipotentPacket where
  G := GLUnitary.Group L.quaternionic L.rows
  U := L.model.U
  rep := F.rep

def unitary (C : Data) (xs : DualPart) (cv : Bool) (pq : Signs) : UnipotentPacket where
  G := C.M.G (cv,pq)
  U := C.Packet (cv,pq) xs
  rep x := C.M.rep (cv,pq) x.val

def other {T : Tower} (C : Charts T) (xs : DualPart) (s : Kind) (z : Signs) :
    UnipotentPacket where
  G := T.G s z
  U := C.Unip xs s z
  rep x := T.rep s z x.val

end UnipotentPacket

/-- The unitary input to Theorem 2.1. No lift, choice of duality
convention, or identification of a recursive output is required. -/
structure UnitaryInput (D : LocalData) (C : Data) {xs : DualPart} {cv : Bool} {pq : Signs}
    {hs : xs.SortedGE} (P : A.Unitary hs cv pq) : Prop where
  family : C ∈ D.unitaryLifts ∪ D.unitaryPackets
  connected : A.Problem.unitary P ∈ D.typeA
  same : Nonempty (P.model.U ≃ C.Packet (cv,pq) xs)
  models : ∀ g b, Split xs (required cv xs) g b → b ≠ [] →
    b.sum + DualPart.Iteration.evenRowSum g ≤ min pq.1 pq.2 →
    Nonempty (GoodUnitary.Registered D C xs cv pq)

namespace UnitaryInput
variable {D : LocalData} [LocalAssumptions D] {C : Data}
  {xs : DualPart} {cv : Bool} {pq : Signs} {hs : xs.SortedGE}
  {P : A.Unitary hs cv pq} (h : UnitaryInput D C P)
include h

theorem cardinal : Nat.card (C.Packet (cv,pq) xs) = unitaryCount cv xs pq :=
  (Nat.card_congr h.same.some).symm.trans (A.Unitary.count_eq h.connected)

theorem positive (x : C.Packet (cv,pq) xs) : Unitarizable (C.M.rep (cv,pq) x.val) := by
  refine GoodUnitary.direct (LocalAssumptions.unitaryStandard C h.family) hs P.positive ?_ ?_ x
  · intro hn
    rw [← h.cardinal]
    have := Finite.of_equiv _ h.same.some
    exact Nat.card_pos
  · intro g b s hb hl
    obtain ⟨B⟩ := h.models g b s hb hl
    obtain ⟨f,hf⟩ := A.Reduction.thm_2_16 B.reduction B.full B.good
    exact ⟨B.J,B.orbit,B.cover,B.signs,⟨B.model⟩,fun u ↦
      ⟨f.symm u,(hf _ _).mpr (f.apply_symm_apply u)⟩⟩

end UnitaryInput

/-- Table 2.1 with its comparison hypotheses. Boolean indices distinguish
the two linear and the two unitary groups. The six remaining families
are distinguished by Kind. Each count expression is indexed by the
same orbit and real form as the packet. -/
inductive Table21 (D : LocalData) [LocalAssumptions D] : UnipotentPacket → Option ℕ → Prop where
  | linear {L : A.Linear} (F : GLUnitary.Family L)
      (hL : A.Problem.linear L ∈ D.typeA) (hF : F ∈ D.linearFamilies L) :
      Table21 D (.generalLinear F) (some (Nat.card (A.Paint L.quaternionic
        (diagram L.rows L.sorted))))
  | unitary {C : Data} {xs : DualPart} {cv : Bool} {pq : Signs} {hs : xs.SortedGE}
      {P : A.Unitary hs cv pq} (e : UnitaryInput D C P) :
      Table21 D (.unitary C xs cv pq) (some (unitaryCount cv xs pq))
  | other {T : Tower} {C : Charts T} {xs : DualPart} {s : Kind} {z : Signs}
      {h : DualOrbit xs (root s)} (g : ConstructionModel D C) (e : PacketInput D C h z) :
      Table21 D (.other C xs s z) (Construction.count? xs s z)

/-- The verification target, using the definition of unitarizability.
Keep it separate from the expanded conclusion below. -/
def Table21.UnitarityStatement : Prop :=
  ∀ {D : LocalData} [LocalAssumptions D] {P : UnipotentPacket} {n : Option ℕ},
    Table21 D P n → ∀ a : P.U, UnitaryLift.Unitarizable (P.rep a)

variable {D : LocalData} [LocalAssumptions D] {P : UnipotentPacket} {n : Option ℕ}
  (d : Table21 D P n)
include d

theorem Table21.count_and_form :
    n = some (Nat.card P.U) ∧ ∀ a, Unitarizable (P.rep a) := by
  cases d with
  | linear F hL hF => exact ⟨congrArg some (A.Linear.count_eq hL).symm,F.unitary hL hF⟩
  | unitary e => exact ⟨congrArg some e.cardinal.symm,e.positive⟩
  | other g e => exact (g.classification e).2

/-- JAMS, p. 6. A continuous positive definite invariant Hermitian form
on every member, subject to the hypotheses specified in Table21. -/
theorem theorem_2_1 (a : P.U) :
    ∃ Q : Hermitian (P.rep a).V, Continuous (fun u : (P.rep a).V × (P.rep a).V ↦ Q.B u.1 u.2) ∧
      Q.Definite 1 ⊤ ∧ ∀ (g : P.G) x y, Q.B ((P.rep a).act g x) ((P.rep a).act g y) = Q.B x y :=
  d.count_and_form.2 a


example : Table21.UnitarityStatement := @theorem_2_1

end BMSZ.Theory
