import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRepresentative
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # The augmentation packet for the full compact action -/

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The scalar representation of the enveloping algebra of the skew matrices. -/
def epsilon (Q : ClassicalSpace V) : UniversalEnvelopingAlgebra ℂ (matrixLie Q) →ₐ[ℂ] ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ (0 : matrixLie Q →ₗ⁅ℂ⁆ ℂ)

/-- The augmentation ideal in the matrix realization. -/
def ideal (Q : ClassicalSpace V) : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q)) :=
  TwoSidedIdeal.ker (epsilon Q)

/-- Simplicity for the entire compact action, including every component. -/
def CompactSimple (M : Pair s) : Prop :=
  Nontrivial M.E ∧ ∀ U : Submodule ℂ M.E, M.action.Stable U → U = ⊥ ∨ U = ⊤

/-- Commutation is tested on the image, without changing the covering group. -/
def Commuting (M : Pair s) : Prop :=
  ∀ g h : G, Commute (M.action.K g) (M.action.K h)

/-- Every commutator lies over the identity and has prescribed scalar one. -/
def TrivialCommutators (s : Cover G Q) (χ : G → ℂ) : Prop :=
  ∀ g h : G, s.rep (g * h * (h * g)⁻¹) = 1 ∧ χ (g * h * (h * g)⁻¹) = 1

/-- The compact multiplication operators attached to a character. -/
def scalar (φ : G →* ℂ) : G →* Module.End ℂ ℂ :=
  (Algebra.ofId ℂ (Module.End ℂ ℂ)).toRingHom.toMonoidHom.comp φ

/-- Test zero differential using the compact curves of the given cover. -/
def Flat (s : Cover G Q) (φ : G →* ℂ) : Prop :=
  ∀ a : Q.k, ∃ c : ℂ → G, c 0 = 1 ∧ ContinuousAt (fun z ↦ s.vacuum (c z)) 0 ∧
    (∀ u : Coordinate V, HasDerivAt (fun z ↦ u (s.rep (c z)).toLinearMap) (u a.val) 0) ∧
    ∀ (x : ℂ) (f : Module.Dual ℂ ℂ), HasDerivAt (fun z ↦ f (scalar φ (c z) x)) 0 0

/-- Characters tested directly on matrices, compact tangent curves and the full kernel. -/
abbrev Label (s : Cover G Q) (χ : G → ℂ) :=
  {φ : G →* ℂ // BMSZ.AC.Rational s (scalar φ) ∧ Flat s φ ∧
    ∀ g : G, s.rep g = 1 → φ g = χ g}

end BMSZ.AC.PacketDescent.Augmentation
