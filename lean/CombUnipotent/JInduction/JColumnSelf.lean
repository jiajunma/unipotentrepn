import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.First
import CombUnipotent.Annihilator.SimpleFamily
import CombUnipotent.JInduction.JPowerDualMultiplicity
import CombUnipotent.JInduction.JDualSimple
import CombUnipotent.JInduction.JOccType
import CombUnipotent.JInduction.JCellSelf
import CombUnipotent.JInduction.JSepExclude
import CombUnipotent.JInduction.JColumnSupport
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JBasalModel

local notation "right_dual_simple" => @BMSZ.Counting.JInduction.right_dual_simple _ _ _ (Submodule.addCommGroup (_ : Submodule ℂ _)) _ _
local notation "R.symmetric_dual_multiplicity" => @BMSZ.Counting.Continuation.AV.Flag.Roots.symmetric_dual_multiplicity _ _ _ (Submodule.addCommGroup (_ : Submodule ℂ _)) _ _

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped ComplexConjugate Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The leading column is self-dual at the full integral group. -/
theorem verma_column_self_dual (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) (hg : ∀ j ∈ Z.strictCell P c lam u, (Z.order P c lam u) < Z.order P c lam j) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) (hb : ∀ j ∈ Z.doubleCell P c lam u, (Z.order P c lam u) ≤ Z.order P c lam j) : Nonempty (Representation.Equiv (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation.dual (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation) := by
  have := R.root_geometry.finite
  have := Powers.finite (E := B.h) ⊤ (Z.order P c lam u)
  let S := (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation
  have h := (verma_cell_first_type Z P c lam u hG hg v f hv hf hc hl hr).2.1
  have hw := verma_cell_self Z P c lam u
  by_contra hn
  have hz := verma_cell_exclude Z P c lam u hG hg v f hv hf hc hl hr hb S.dual
    (right_dual_simple S h.1)
    (verma_simple_column_dual Z P c lam u (Z.order P c lam u) (v u) (f u)
      (hv u hw) (hf u hw) (hc u hw))
    hn (Z.order P c lam u) le_rfl
  rw [R.symmetric_dual_multiplicity (Z.order P c lam u) S] at hz
  have h1 : finrank ℂ (S.IntertwiningMap (R.symmetric (Z.order P c lam u))) = 1 :=
    h.2.at_degree
  exact Nat.one_ne_zero (h1.symm.trans hz)

end BMSZ.Counting.Continuation.AV.Standards
