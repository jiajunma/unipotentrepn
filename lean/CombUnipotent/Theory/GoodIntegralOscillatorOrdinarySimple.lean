import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryPair
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryQuotient

/-! # From bilinear Howe duality to maximal proper closed subspaces -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.StarExact Analysis.QuotientDual
open GoodCoinvariant
open scoped Classical

namespace OscillatorChoice.Rallis.OrdinaryPair

variable {P : GoodCoinvariant.Pair} {X : Theory.Action P.source.G}
  {Y V Z : Theory.Action P.target.G} (q : P.Projection X Y)
  (h : P.Howe) (hx : X ∈ P.source.cw) (sx : X.Simple)

/-- The target category is closed under the simple Hausdorff quotients
associated with its own objects. -/
def SimpleQuotients {G : Type} [Group G] (D : Set (Theory.Action G)) : Prop :=
  ∀ A ∈ D, ∀ B, A.Quotient B → B.Simple → B ∈ D

open InducedUnitary (operators)

include q h hx sx in
theorem unique (d : SimpleQuotients P.target.cw) (hy : Y ∈ P.target.cw) :
    Howe (operators Y) := by
  have mem (U : invariant Y) (hu : MaximalIn (whole (operators Y)) U) :
      head Y U ∈ P.target.cw :=
    d Y hy _ ⟨_,equivariant Y U,onto Y U,openMap Y U⟩ (simple_head Y U hu)
  have aux (U V : invariant Y) (hu : MaximalIn (whole (operators Y)) U)
      (hv : MaximalIn (whole (operators Y)) V) : U ≤ V := by
    intro x hx'
    exact (vanishes Y V x).mp <| kernel_le q h hx sx
      (mem U hu) (simple_head Y U hu) (mem V hv) (simple_head Y V hv)
      _ _ (equivariant Y U) (equivariant Y V) (onto Y U) (onto Y V)
      (openMap Y U) (openMap Y V) ((vanishes Y U x).mpr hx')
  exact fun U V hu hv ↦ le_antisymm (aux U V hu hv) (aux V U hv hu)

variable {S R : ClassicalGroup} (W : OscillatorChoice.Standard R S)
  (C : Set (Theory.Action S.G)) (D : Set (Theory.Action R.G))

theorem howe (hs : scalar S ∈ C) (d : SimpleQuotients D)
    (hc : (pair W C D).Closed) (hh : (pair W C D).Howe) : Howe (residual W.Ω) :=
  unique (projection W C D) hh hs (scalar_simple S) d (member W C D hs hc)

end OscillatorChoice.Rallis.OrdinaryPair

end BMSZ.Theory.GoodIntegral
