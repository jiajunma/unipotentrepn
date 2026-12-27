import CombUnipotent.Fock.OppositionDual
import CombUnipotent.Fock.CovariantConvention
import CombUnipotent.Unitary.FixedPacket

/-! # The conjugated embedding and the printed unitary recursion -/

noncomputable section

namespace BMSZ.UnitaryFock.Opposition
open Module LinearMap BMSZ.Theory BMSZ.UnitaryFock.Covariant
open BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate

open BMSZ.TypeA BMSZ.Orbit UnitaryLift

/-- Coordinates and the deck condition in the definition of the set of
genuine Casselman–Wallach classes. -/
structure Context (D : Data) where
  coordinates : Coordinates D.M
  genuine : ∀ g x, x ∈ D.cw g → Genuine (coordinates g) (D.M.rep g x)

namespace Context
variable {D : Data} (S : Context D)

/-- The only MVW input needed for the alternative convention.
Its groups are ordinary unitary groups. Its domain is restricted to
the specified irreducible smooth representations and their duals. -/
def OrdinaryMVW : Prop :=
  ∀ g x (h : D.Simple g x) (hd : D.Simple g (D.M.dual g x)),
    Nonempty (Comparison (involution (plain g))
      (down false (S.genuine g x h.1)) (down true (S.genuine g _ hd.1)))

theorem comparison (h : S.OrdinaryMVW) (d : D.Duality) {g x} (hx : D.Simple g x) :
    Nonempty (Comparison (S.coordinates.theta g)
      (D.M.rep g x) (D.M.rep g (D.M.dual g x))) :=
  (comparison_iff _ _).mp (h g x hx (d.admissible g x hx))

theorem recursion_mvw (h : S.OrdinaryMVW) (H : D.Inputs) : S.coordinates.MVW :=
  fun t ↦ S.comparison h H.duality (D.run H t).simple

theorem recursion (h : S.OrdinaryMVW) (H : D.Inputs) :
    S.coordinates.alternate.Printed ∧ ∀ t : PUP,
      D.Result t (S.coordinates.alternate.run false t) := by
  refine ⟨S.coordinates.printed H.completions (S.recursion_mvw h H),?_⟩
  intro t
  rw [S.coordinates.same_run]
  exact D.run H t

variable (H : D.Inputs) {xs : DualPart} {cv : Bool} (hs : xs.SortedGE)
  (hp : ∀ k ∈ xs, 0 < k) (hg : TypeA.Good cv xs) (pq : Signs)

def construct (u : UnitFixed (diagram xs hs) pq) : D.Packet (cv,pq) xs :=
  ⟨S.coordinates.alternate.run false (pupFixed hs hp hg pq u),by
    rw [S.coordinates.same_run]
    exact (D.construct H hs hp hg pq u).property⟩

theorem construct_eq : S.construct H hs hp hg pq = D.construct H hs hp hg pq := by
  funext u
  exact Subtype.ext (S.coordinates.same_run _)

/-- With the ordinary MVW input, the full conjugate convention of
Theorem 12.5 uses precisely the unmodified printed recurrence.
The cardinality premise is the counting theorem for this packet. -/
theorem bijective (h : S.OrdinaryMVW)
    (hfin : Finite (D.Packet (cv,pq) xs))
    (hc : Nat.card (D.Packet (cv,pq) xs) = Nat.card (UnitFixed (diagram xs hs) pq)) :
    S.coordinates.alternate.Printed ∧ Function.Bijective (S.construct H hs hp hg pq) ∧
      ∀ x : D.Packet (cv,pq) xs, Unitarizable (D.M.rep (cv,pq) x.val) := by
  have hb := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨D.injective H hs hp hg pq,hc.symm⟩
  rw [S.construct_eq]
  refine ⟨(S.recursion h H).1,hb,?_⟩
  intro x
  obtain ⟨u,rfl⟩ := hb.2 x
  exact (D.fixed H hs hp hg pq u).2.2.2.2.1

end Context

end BMSZ.UnitaryFock.Opposition
