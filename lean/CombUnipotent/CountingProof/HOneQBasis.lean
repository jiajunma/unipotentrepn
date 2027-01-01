import CombUnipotent.CountingProof.HeckeComponent

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The operator on a coordinate vector. -/
theorem componentOperator_basis [Fintype I] (g : G) (j : Component ρ d o) :
    componentOperator ρ d o g ((Pi.basisFun ℂ (Component ρ d o)) j) =
      fun k : Component ρ d o => basedEntry ρ d g j.val k.val := by
  unfold componentOperator
  apply Basis.constr_basis

end BMSZ.Counting.Hecke
