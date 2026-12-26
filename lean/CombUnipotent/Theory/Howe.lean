import CombUnipotent.Theory.Continuous
import CombUnipotent.Orbit.Signed

/-! # Howe's theorems used in Construction §§3.4, 5, 6.1 and 10.3

The representation supplied to the coinvariant functor is the source itself.
With the usual Hom convention for the oscillator relation the source would
therefore appear with a contragredient. All labels denote isomorphism classes.
-/

namespace BMSZ.Theory
open Analysis (Kind)
open Orbit (Signs)

/-- A tower of groups, their representations and the tensor products
ω(s,z,u) ⊗̂ x. The CW subcategories, the completed tensor products and the
normalization of the oscillator representation are data of the model.
The quotient in the definition of the lift is specified by its actual kernel. -/
structure Tower where
  G : Kind → Signs → Type
  [group : ∀ s z, Group (G s z)]
  A : Type
  rep : ∀ s z, A → Action (G s z)
  cw : Kind → Signs → Set A
  pair : Kind → Signs → Signs → Prop
  tensor : ∀ (s : Kind) z u, A → Action (G s z × G s.dual u)
  lift : Kind → Signs → Signs → A → A
  coinvariants : ∀ {s z u x}, pair s z u → x ∈ cw s.dual u →
    (tensor s z u x).Coinvariants (rep s z (lift s z u x))

attribute [instance] Tower.group

namespace Tower
variable (T : Tower)

/-- Irreducibility in the given Casselman–Wallach category. -/
def Irr (s : Kind) (z : Signs) (x : T.A) : Prop :=
  x ∈ T.cw s z ∧ (T.rep s z x).Simple

/-- The graph of irreducible quotients of the full lift. In particular
this does not postulate nonvanishing of the lift. -/
def Corresponds (s : Kind) (z u : Signs) (x y : T.A) : Prop :=
  T.pair s z u ∧ T.Irr s.dual u x ∧ T.Irr s z y ∧
    (T.rep s z (T.lift s z u x)).Quotient (T.rep s z y)

/-- Howe, as used at the end of §6.1. -/
def HoweCW : Prop :=
  ∀ {s z u x}, T.pair s z u → x ∈ T.cw s.dual u → T.lift s z u x ∈ T.cw s z

/-- Howe duality on the quotient graph, in both directions. -/
structure HoweDuality : Prop where
  target : ∀ {s z u x y v}, T.Corresponds s z u x y → T.Corresponds s z u x v → y = v
  source : ∀ {s z u x w y}, T.Corresponds s z u x y → T.Corresponds s z u w y → x = w

/-- The multiplicity-one part of Howe's theorem. Uniqueness up to
isomorphism alone would allow a direct sum of several identical quotients. -/
def HoweMultiplicity : Prop :=
  ∀ {s z u x y}, T.pair s z u → T.Irr s.dual u x → T.Irr s z y →
    (T.rep s z (T.lift s z u x)).AtMostOne (T.rep s z y)

end Tower
end BMSZ.Theory
