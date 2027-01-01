import CombUnipotent.CountingProof.HeckeComponent
import CombUnipotent.CountingProof.HOneQCoord

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Evaluation on an arbitrary vector. -/
theorem componentOperator_apply [Fintype I] (g : G) (x : Component ρ d o → ℂ) (k : Component ρ d o) :
    componentOperator ρ d o g x k =
      ∑ j : Component ρ d o, x j * basedEntry ρ d g j.val k.val := by
  classical
  let e := Pi.basisFun ℂ (Component ρ d o)
  calc
    componentOperator ρ d o g x k =
        componentOperator ρ d o g (∑ j, e.repr x j • e j) k := by
      rw [e.sum_repr]
    _ = ∑ j : Component ρ d o, x j * basedEntry ρ d g j.val k.val := by
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      have hx : e.repr x j = x j :=
        Pi.basisFun_repr ℂ (Component ρ d o) x j
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hx]
      exact congrArg (fun z => x j * z)
        (componentOperator_entry ρ d o g j k)

end BMSZ.Counting.Hecke
