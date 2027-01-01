import CombUnipotent.CountingProof.HOneWAction
import CombUnipotent.CountingProof.HOneWTI
import CombUnipotent.CountingProof.HOneWCI

/-!
# Specialization of the H11 regular action to the wall calculation

The functions underlying both bases are the actual specialized columns.
The right factor acts by inverse right multiplication on indices.
-/

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The product of the regular actions in the convention of the wall calculation. -/
def doubleAction (W : Type) [Group W] : Representation ℂ (W × W) (W → ℂ) :=
  Classical.choose (regular_action_exists W)

/-- The complex basis given by the canonical columns at one. -/
def columnBasis [Fintype W] : Basis W ℂ (W → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (complexColumn cs) (complexColumn_independent cs)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

/-- The complex basis given by the signed inverse transpose. -/
def simpleBasis [Fintype W] {b : W} (hb : cs.IsLongest b) : Basis W ℂ (W → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (complexDual cs b) (complexDual_independent cs hb)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

/-- Coefficient of the translate of basis vector i at basis vector j. -/
def regularEntry (d : Basis W ℂ (W → ℂ)) (p : W × W) (i j : W) : ℂ :=
  d.repr (doubleAction W p (d i)) j

end BMSZ.Counting.Hecke
