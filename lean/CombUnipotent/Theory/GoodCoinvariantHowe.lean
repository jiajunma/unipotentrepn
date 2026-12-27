import CombUnipotent.Theory.Howe
import CombUnipotent.Unitary.Series
import CombUnipotent.Analysis.TensorQuotientSpace

/-! # Howe's statements on actual actions and continuous bilinear maps -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (CompletedTensor pureTensor)
open UnitaryLift (ShortExact)
open scoped Classical

/-- Smooth objects before taking isomorphism classes. -/
structure Category where
  G : Type
  [group : Group G]
  cw : Set (Action G)

attribute [instance] Category.group

/-- A composition series in the actual category, with no indexing set
of class representatives. -/
inductive Length (C : Category) : Action C.G → Prop
  | zero {X} (h : Subsingleton X.V) : Length C X
  | step {U X Y} (hu : U ∈ C.cw) (hx : X ∈ C.cw) (hy : Y ∈ C.cw)
      (e : ShortExact U X Y) (s : Y.Simple) (tail : Length C U) : Length C X

def Category.FiniteLength (C : Category) : Prop := ∀ X ∈ C.cw, Length C X

/-- The target factor acts first. The oscillator is part of the given
dual pair, including its specified central normalization. -/
structure Pair where
  source : Category
  target : Category
  W : Action (target.G × source.G)

def Isomorphic {G : Type} [Group G] (X Y : Action G) : Prop :=
  ∃ i : X.V ≃L[ℂ] Y.V, ∀ g x, i (X.act g x) = Y.act g (i x)

namespace Pair

variable (P : Pair)

/-- The quotient convention in (3.16) inserts the given source into
the tensor. Its contragredient occurs on the Hom side. -/
structure Joint (X : Action P.source.G) (Y : Action P.target.G) where
  B : X.V →ₗ[ℂ] P.W.V →ₗ[ℂ] Y.V
  continuous : Continuous fun v : X.V × P.W.V ↦ B v.1 v.2
  equivariant : ∀ g h x w, B (X.act h x) (P.W.act (g,h) w) = Y.act g (B x w)

def Related (X : Action P.source.G) (Y : Action P.target.G) : Prop :=
  X ∈ P.source.cw ∧ X.Simple ∧ Y ∈ P.target.cw ∧ Y.Simple ∧
    ∃ J : P.Joint X Y, ∃ x w, J.B x w ≠ 0

/-- Strong Howe duality on actual irreducible objects. This makes
no claim of existence of an irrep corresponding to every source. -/
structure Howe : Prop where
  target : ∀ {X Y Z}, P.Related X Y → P.Related X Z → Isomorphic Y Z
  source : ∀ {X U Y}, P.Related X Y → P.Related U Y → Isomorphic X U
  multiplicity : ∀ {X Y}, X ∈ P.source.cw → X.Simple → Y ∈ P.target.cw → Y.Simple →
    ∀ f g : P.Joint X Y, (∃ x w, f.B x w ≠ 0) → ∃ c : ℂ, ∀ x w, g.B x w = c • f.B x w

/-- The ordinary smooth category is closed under Hausdorff full theta
lifts. No assertion of simplicity or nonvanishing is included. -/
def Closed : Prop :=
  ∀ X ∈ P.source.cw, ∀ F : Action (P.target.G × P.source.G),
    (∃ i : CompletedTensor X.V P.W.V ≃L[ℂ] F.V,
      ∀ g h x w, i (pureTensor (X.act h x) (P.W.act (g,h) w)) =
        F.act (g,h) (i (pureTensor x w))) →
    ∀ Y, F.Coinvariants Y → Y ∈ P.target.cw

end Pair

end BMSZ.Theory.GoodCoinvariant
