import CombUnipotent.Theory.JAMSLeftIdeals

/-! # Central characters on an actual cyclic vector -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]

/-- The scalar by which each central element acts on the cyclic vector
of the quotient of the left regular module by the given relations. -/
def onGenerator (I : Submodule A A) (χ : Subalgebra.center ℂ A →ₐ[ℂ] ℂ) : Prop :=
  ∀ z : Subalgebra.center ℂ A, z.val - algebraMap ℂ A (χ z) ∈ I

/-- Transfer characters along the induced equivalence of centers. -/
def pullCharacter (e : A ≃ₐ[ℂ] B) (χ : Subalgebra.center ℂ B →ₐ[ℂ] ℂ) :
    Subalgebra.center ℂ A →ₐ[ℂ] ℂ :=
  χ.comp (Subalgebra.centerCongr e).toAlgHom

end BMSZ.Theory.Paper.JAMS.Family
