import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JCellInternal

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- An actual forward path with a return lifts to the subtype of the double cell. -/
theorem verma_cell_path (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (hu : u ∈ Z.doubleCell P c lam u) (j : R.weyl) (hf : Z.below P c lam u j) : ∀ hj : j ∈ Z.doubleCell P c lam u, ReflTransGen (fun j k : ↥(Z.doubleCell P c lam u) => edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j.val k.val ∨ edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j.val k.val) (⟨u, hu⟩ : ↥(Z.doubleCell P c lam u)) ⟨j, hj⟩ := by
  induction hf with
  | refl =>
      intro hj
      exact ReflTransGen.refl
  | tail hprev hedge ih =>
      intro hk
      have hy := verma_cell_internal Z P c lam u _ _ hprev hedge hk.2
      exact ReflTransGen.tail (ih hy) hedge

end BMSZ.Counting.Continuation.AV.Standards
