import CombUnipotent.AC.HCIrreducible
import CombUnipotent.AC.HCAnnihilator
import CombUnipotent.Construction.Parameters

/-! # Fixed-signature counting on algebraic pairs

The compact group in the covering datum acts on the entire module.
In particular, equivalence sees every component and every element over the identity.
The ideal and the sector are fixed before a family of representatives is considered.
-/

noncomputable section

namespace BMSZ.AC.PacketDescent

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- An object before any simplicity, finiteness, ideal or central-character test. -/
structure Pair (s : Cover G Q) where
  E : Type
  [add : AddCommGroup E]
  [module : Module ℂ E]
  action : HC s E

attribute [instance] Pair.add Pair.module

/-- Isomorphism intertwines the Lie algebra and the full compact action. -/
def Same (M N : Pair s) : Prop :=
  ∃ e : M.E ≃ₗ[ℂ] N.E, HC.Respects M.action N.action e.toLinearMap

/-- Every finite-dimensional compact test has finite multiplicity.
The space of intertwining maps is a linear subspace, so one may take its span. -/
def Admissible (M : Pair s) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (t : G →* End ℂ W),
    FiniteDimensional ℂ (Submodule.span ℂ
      {f : W →ₗ[ℂ] M.E | ∀ g x, f (t g x) = M.action.K g (f x)})

/-- A finite set generates under the complex Lie algebra. -/
def Generated (M : Pair s) : Prop :=
  ∃ S : Finset M.E, ∀ U : Submodule ℂ M.E,
    (∀ x ∈ S, x ∈ U) → (∀ a x, x ∈ U → M.action.D a x ∈ U) → U = ⊤

variable (I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q)))
  (χ : G → ℂ)

/-- The specified action over the identity, including the rank-zero cover. -/
def Sector (M : Pair s) : Prop :=
  ∀ g : G, s.rep g = 1 → ∀ x, M.action.K g x = χ g • x

/-- The simple pair modules counted at a fixed enveloping ideal and kernel action. -/
def Member (M : Pair s) : Prop :=
  M.action.Irreducible ∧ Admissible M ∧ Generated M ∧
    I ≤ M.action.fibre.ann ∧ Sector χ M

/-- Only arbitrary finite lists are bounded. No ambient system of representatives is given. -/
def ListBound (s : Cover G Q) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (X : Fin m → Pair s), (∀ i, Member I χ (X i)) →
    (∀ i j, Same (X i) (X j) → i = j) → m ≤ n

end BMSZ.AC.PacketDescent
