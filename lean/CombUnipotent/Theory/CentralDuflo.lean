import CombUnipotent.Theory.CentralMaximal
import CombUnipotent.Analysis.IntegralTenCenter

/-! # Duflo's theorem for characters of the full center

The same definition is used on the type A groups and on the special
orthogonal branches. The assertion is an input on the designated
enveloping algebras.
-/

noncomputable section
namespace BMSZ.Theory.TypeAPacket

variable {R : Type} [Ring R] [Algebra ℂ R]

abbrev Character (R : Type) [Ring R] [Algebra ℂ R] := (Subalgebra.center ℂ R) →ₐ[ℂ] ℂ

/-- The containment of the kernel in JAMS p. 5. -/
def Over (χ : Character R) (I : TwoSidedIdeal R) : Prop :=
  ∀ z : Subalgebra.center ℂ R, χ z = 0 → z.val ∈ I

/-- Duflo's classical assertion, for arbitrary characters of the center. -/
def Duflo (R : Type) [Ring R] [Algebra ℂ R] : Prop :=
  ∀ χ : Character R, ∃! I : TwoSidedIdeal R, IsCoatom I ∧ Over χ I

def maximal (u : Duflo R) (χ : Character R) : TwoSidedIdeal R := (u χ).exists.choose

theorem maximal_spec (u : Duflo R) (χ : Character R) :
    IsCoatom (maximal u χ) ∧ Over χ (maximal u χ) := (u χ).exists.choose_spec

end BMSZ.Theory.TypeAPacket
