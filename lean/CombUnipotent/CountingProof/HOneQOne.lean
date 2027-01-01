import CombUnipotent.CountingProof.HeckeComponent
import CombUnipotent.CountingProof.HOneQCoord
import CombUnipotent.CountingProof.HOneQIdentity

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The identity on the component. -/
theorem componentOperator_one [Fintype I] : componentOperator ρ d o 1 = 1 := by
  apply (Pi.basisFun ℂ (Component ρ d o)).ext
  intro j
  funext k
  change
    componentOperator ρ d o 1 ((Pi.basisFun ℂ (Component ρ d o)) j) k =
      (Pi.basisFun ℂ (Component ρ d o)) j k
  rw [componentOperator_entry, basedEntry_one, Pi.basisFun_apply]
  by_cases h : j = k
  · subst k
    simp [Pi.single_apply]
  · have hv : j.val ≠ k.val := by
      intro hv
      exact h (Subtype.ext hv)
    have hrev : k ≠ j := Ne.symm h
    have hvrev : k.val ≠ j.val := Ne.symm hv
    simp [Pi.single_apply, h, hv, hrev, hvrev]

end BMSZ.Counting.Hecke
