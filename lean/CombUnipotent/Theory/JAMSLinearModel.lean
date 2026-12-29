import CombUnipotent.Theory.JAMSLinearEquivalence

/-! # Passage to the full endomorphism algebra on the underlying complex space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The full matrix Lie algebra in a basis, including the zero-dimensional case. -/
def endEquiv (B : Basis (Fin n) ℂ V) :
    Family.linear.Lie n ≃ₗ⁅ℂ⁆ Module.End ℂ V :=
  LieEquiv.ofBijective (asEnd B) ⟨end_injective B, end_surjective B⟩

/-- Inverse changes of Lie model lift to inverse algebra maps. -/
def envelopingEquiv {L M : Type} [LieRing L] [LieAlgebra ℂ L]
    [LieRing M] [LieAlgebra ℂ M] (e : L ≃ₗ⁅ℂ⁆ M) :
    UniversalEnvelopingAlgebra ℂ L ≃ₐ[ℂ] UniversalEnvelopingAlgebra ℂ M :=
  AlgEquiv.ofAlgHom (extendLie e) (extendLie e.symm) (extendLie_comp e.symm) (extendLie_comp e)

/-- Send a matrix generator to its action on columns of the basis. -/
def linearModel (B : Basis (Fin n) ℂ V) :
    Family.linear.U n ≃ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (Module.End ℂ V) :=
  envelopingEquiv (endEquiv B)

end BMSZ.Theory.Paper.JAMS.Family
