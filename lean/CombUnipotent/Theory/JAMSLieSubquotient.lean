import CombUnipotent.Theory.JAMSGenerators
import CombUnipotent.Theory.JAMSFiniteCriterion

/-! # Quotients of invariant subspaces of an enveloping algebra module -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family

open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {f : Family} {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The element preserves the source subspace and acts on its quotient via the given map. -/
def SectionStep (d : f.U n →ₐ[ℂ] Module.End ℂ V) (e : f.U n →ₐ[ℂ] Module.End ℂ W)
    (S : Submodule ℂ V) (q : S →ₗ[ℂ] W) (a : f.U n) : Prop :=
  ∀ v : S, ∃ w : S, (w : V) = d a v ∧ q w = e a (q v)

/-- A surjective map from a Lie submodule. The intertwining equations are required
only on Lie generators. The map need not split equivariantly. -/
def LieSubquotient (d : f.U n →ₐ[ℂ] Module.End ℂ V) (e : f.U n →ₐ[ℂ] Module.End ℂ W) : Prop :=
  ∃ (S : Submodule ℂ V) (q : S →ₗ[ℂ] W), Function.Surjective q ∧
    ∀ x : f.Lie n, SectionStep d e S q (ι ℂ x)

/-- A finite-dimensional nonzero quotient of a possibly infinite-dimensional Lie submodule. -/
def FiniteLieSubquotient (d : f.U n →ₐ[ℂ] Module.End ℂ V) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : Nontrivial W)
    (_ : FiniteDimensional ℂ W) (e : f.U n →ₐ[ℂ] Module.End ℂ W), LieSubquotient d e

end BMSZ.Theory.Paper.JAMS.Family
