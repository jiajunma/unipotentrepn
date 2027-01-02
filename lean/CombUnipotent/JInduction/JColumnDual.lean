import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.First
import CombUnipotent.Annihilator.SimpleFamily
import CombUnipotent.JInduction.JColumnVerma
import CombUnipotent.JInduction.JVermaExpand
import CombUnipotent.JInduction.JColumnReflect
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped ComplexConjugate Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Nonzero action of the Verma element of the simple basis vector passes to the contragredient. -/
theorem verma_simple_dual_support (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (U : Representation ℂ R.weyl X) (hn : U.asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) ≠ 0) : U.dual.asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) ≠ 0 := by
  have := R.root_geometry.finite
  letI := Fintype.ofFinite ↥R.weyl
  rw [verma_element_expansion Z P c lam] at hn
  rw [verma_element_expansion Z P c lam]
  exact column_dual_support
    (fun j => (Z.basis P c lam).b.repr ((Z.irreducible P c lam) u) j)
    (fun j => verma_simple_real Z P c lam u j) U hn

end BMSZ.Counting.Continuation.AV.Standards
