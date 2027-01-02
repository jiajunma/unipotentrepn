import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.First
import CombUnipotent.Annihilator.SimpleFamily
import CombUnipotent.JInduction.JColumnCoefficients

local notation "column_real_coefficients" => @BMSZ.Counting.JInduction.column_real_coefficients _ (Submodule.addCommGroup (_ : Submodule ℂ _)) _ _ _

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped ComplexConjugate Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The Verma coefficients of the simple coherent family are real. -/
theorem verma_simple_real (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (j : R.weyl) : conj ((Z.basis P c lam).b.repr ((Z.irreducible P c lam) u) j) = (Z.basis P c lam).b.repr ((Z.irreducible P c lam) u) j := by
  have := R.root_geometry.finite
  letI := Fintype.ofFinite ↥R.weyl
  refine column_real_coefficients (Z.basis P c lam).b (Z.irreducible P c lam) ?_ u j
  intro i k
  simp only [Z.direct P c lam i k, map_natCast]

end BMSZ.Counting.Continuation.AV.Standards
