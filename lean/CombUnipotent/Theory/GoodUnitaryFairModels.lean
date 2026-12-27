import CombUnipotent.Theory.GoodUnitaryFairRoot
import CombUnipotent.Theory.GoodUnitaryFairOccurs
import CombUnipotent.Fock.CovariantConvention

/-! # From ordinary weakly fair modules to the good-parity assertion on JAMS p. 90 -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Covariant Covariant.Signature UnitaryLift

/-- The indexed family A_q(lambda) of normalized derived functor
modules on ordinary unitary groups. Indices run over all ordered
signatures and all integral determinant powers. The family itself
is external data. -/
abbrev Derived := ∀ (pq : Signs) (B : Blocks pq), (B.Index → ℤ) → Action (group (Blocks.Full pq))

/-- The general weakly fair theorem for unitary inducing lines. -/
def Vogan (F : Derived) : Prop :=
  ∀ (pq : Signs) (B : Blocks pq) (l : B.Index → ℤ),
    Unitarizable (GLUnitary.line ((Units.coeHom ℂ).comp (B.character l))) →
    B.WeaklyFair l → Unitarizable (F pq B l)

/-- The realization only specifies a square root and a nonzero
continuous intertwiner. It asserts no unitarity or fairness. -/
def Realized (F : Derived) {g : GroupLabel} {H : Type} [Group H] (e : H ≃* group g)
    (X : Action H) (xs : DualPart) : Prop :=
  ∃ B : Blocks g.2, B.lengths = xs ∧ ∃ l, B.SquareRoot g.1 l ∧
    Occurs X (retwist e (F g.2 B l))

variable {F : Derived} {g : GroupLabel} {H : Type} [Group H]
  {e : H ≃* group g} {X : Action H} {xs : DualPart}

theorem Realized.canonical (h : Realized F e X xs) :
    ∃ B : Blocks g.2, B.lengths = xs ∧ TypeA.Good g.1 B.lengths ∧
      B.WeaklyFair (B.weight g.1) ∧
      translate g.1.toNat (B.infinitesimal (B.weight g.1)) = parameter xs ∧
      Occurs X (retwist e (F g.2 B (B.weight g.1))) := by
  obtain ⟨B,rfl,l,hl,hi⟩ := h
  obtain ⟨hg,rfl⟩ := B.unique_root hl
  exact ⟨B,rfl,hg,B.weaklyFair hg,B.genuine_parameter hg,hi⟩

theorem Realized.genuine (h : Realized F e X xs) (hs : X.Simple) :
    Opposition.Genuine e X := by
  obtain ⟨_,_,_,_,hi⟩ := h
  exact hi.genuine hs

theorem Realized.unitary (h : Realized F e X xs) (hv : Vogan F) (hs : X.Simple) :
    Unitarizable X := by
  obtain ⟨B,_,l,hl,hi⟩ := h
  exact hi.unitarizable hs ((retwist_unitary e).mpr
    (hv _ B l (B.character_line l) (B.fair_of_root hl)))

/-- The classification part of the p. 90 input, with an explicit
global phase for a determinant cover. -/
def Classification (D : Data) (S : Coordinates D.M) (F : Derived) : Prop :=
  ∀ (t : PUP) (x : D.Packet t.group t.shape.colLens),
    Realized F (S t.group) (D.M.rep t.group x.val) t.shape.colLens

structure Models (D : Data) where
  coordinates : Coordinates D.M
  derived : Derived
  weak : Vogan derived
  realize : Classification D coordinates derived

theorem Models.standard {D : Data} (M : Models D) : D.StandardUnitarity :=
  fun t x ↦ (M.realize t x).unitary M.weak x.property.1.2

end BMSZ.Theory.GoodUnitary.Fair
