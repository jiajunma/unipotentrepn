import CombUnipotent.Annihilator.CycleInput
import CombUnipotent.Annihilator.CartanPolynomial

/-!
# The polynomial model of the Springer representation

Use actual polynomial functions on the Cartan. Equality of subspaces
will be sufficient to recover the orbit.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


/-- Stability for a group acting by linear endomorphisms. -/
def Preserves {G E : Type} [Group G] [AddCommGroup E] [Module ℂ E]
    (σ : Representation ℂ G E) (S : Submodule ℂ E) : Prop :=
  ∀ g : G, ∀ x ∈ S, σ g x ∈ S

/-- An actual nonzero simple invariant subspace. -/
def SimpleSpace {G E : Type} [Group G] [AddCommGroup E] [Module ℂ E]
    (σ : Representation ℂ G E) (S : Submodule ℂ E) : Prop :=
  S ≠ ⊥ ∧ Preserves σ S ∧ ∀ U : Submodule ℂ E, U ≤ S → Preserves σ U → U ≠ ⊥ → U = S

/-- Codimension of an orbital closure in the negative coordinates. -/
def degreeOf (O : D.Orbit) : ℕ := R.positive.card - O.half

/-- The polynomial realization for the trivial local system, with the
regular orbit in degree zero. -/
def gamma (O : D.Orbit) : Submodule ℂ (B.h → ℂ) :=
  Submodule.span ℂ (R.cycle '' {X | B.Orbital O X})

theorem gamma_le (O : D.Orbit) : R.gamma O ≤ Powers.space ⊤ (R.degreeOf O) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X,hX,rfl⟩
  have he := R.cycle_mem X
  rw [show DualSpace.dim X = O.half from hX.2.2.2] at he
  exact he

/-- Issue 176. Only the orbital geometry and the action on the
Cartan are involved in the irreducibility and separation assertions. -/
def PolynomialSpringer : Prop :=
  (∀ O : D.Orbit, SimpleSpace R.onCartan (R.gamma O)) ∧ Function.Injective R.gamma

end Flag.Roots
end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

variable {D : LieData} {B : Flag D}

class OrbitalPolynomials (R : B.Roots) : Prop where
  springer : R.PolynomialSpringer

end BMSZ.LocalAssumptions
