import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.First
import CombUnipotent.Annihilator.SimpleFamily
import CombUnipotent.JInduction.JSepMember
import CombUnipotent.JInduction.JColumnDual
import CombUnipotent.JInduction.JColumnActive
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JBasalModel

local notation "verma_simple_dual_support" => @BMSZ.Counting.Continuation.AV.Standards.verma_simple_dual_support _ _ _ _ _ _ _ _ (Submodule.addCommGroup (_ : Submodule ℂ _)) _

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped ComplexConjugate Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The contragredient of the actual leading column is supported on the principal image. -/
theorem verma_simple_column_dual (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (d : ℕ) (v : ↥(Powers.space (E := B.h) ⊤ d)) (f : ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hf : f ≠ 0) (hc : ∀ x, (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) x = f x • v) : (∃ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), (rankColumn (R.symmetric d) v).toRepresentation.dual.asAlgebraHom a ≠ 0) := by
  refine ⟨vermaElement Z P c lam ((Z.irreducible P c lam) u),
    verma_principal_mem Z P c lam u, ?_⟩
  exact verma_simple_dual_support Z P c lam u
    (rankColumn (R.symmetric d) v).toRepresentation
    (verma_simple_column_active Z P c lam u d v f hv hf hc)

end BMSZ.Counting.Continuation.AV.Standards
