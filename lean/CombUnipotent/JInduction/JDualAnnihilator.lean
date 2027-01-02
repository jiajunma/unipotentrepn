import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- The common kernel of an invariant dual subspace is invariant. -/
theorem right_dual_annihilator (U : Representation ℂ G X) (W : Subrepresentation U.dual) :
    ∀ g : G, ∀ x ∈ W.toSubmodule.dualCoannihilator,
      U g x ∈ W.toSubmodule.dualCoannihilator := by
  intro g x hx
  apply (Submodule.mem_dualCoannihilator (U g x)).mpr
  intro φ hφ
  have h := (Submodule.mem_dualCoannihilator x).mp hx (U.dual (g⁻¹) φ)
    (W.apply_mem_toSubmodule (g⁻¹) hφ)
  change φ (U (g⁻¹)⁻¹ x) = 0 at h
  rw [inv_inv] at h
  exact h

end BMSZ.Counting.JInduction
