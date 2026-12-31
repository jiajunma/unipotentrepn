import CombUnipotent.AC.PacketObjects
import CombUnipotent.Analysis.PositiveForm
import CombUnipotent.Howe.SheetDensity

/-! # Full pair classes and invariant forms in the fixed packet -/

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical ComplexConjugate
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Transport the actual sesquilinear form along a complex linear equivalence. -/
def transport (M N : Pair s) (e : M.E ≃ₗ[ℂ] N.E) (B : Analysis.Positive.Form M.E) :
    Analysis.Positive.Form N.E :=
  ((B.comp e.symm.toLinearMap).flip.comp e.symm.toLinearMap).flip

/-- Invariance under the full preimage of the real compact group and infinitesimal invariance in
the indicated real directions. Integration is a separate assertion. -/
def PositiveOn (𝔤₀ : Set Q.g) (M : Pair s) (B : Analysis.Positive.Form M.E) : Prop :=
  (∀ x y, conj (B y x) = B x y) ∧
  (∀ x, x ≠ 0 → 0 < (B x x).re) ∧
  (∀ g : s.realCompact, ∀ x y, B (M.action.K g.val x) (M.action.K g.val y) = B x y) ∧
  (∀ a ∈ 𝔤₀, ∀ x y, B (M.action.D a x) y + B x (M.action.D a y) = 0)

variable (I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q)))
  (χ : G → ℂ)

/-- Classes of simple pairs with the specified ideal bound and kernel action. -/
abbrev PacketClass (s : Cover G Q) :=
  Quot (fun M N : {P : Pair s // Member I χ P} => Same M.val N.val)

/-- Send an actual member to its class for the full compact and Lie actions. -/
def toClass (M : Pair s) (h : Member I χ M) : PacketClass I χ s :=
  Quot.mk _ ⟨M, h⟩

end BMSZ.AC.PacketDescent
