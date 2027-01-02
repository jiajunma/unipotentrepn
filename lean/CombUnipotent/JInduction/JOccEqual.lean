import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathPath
import CombUnipotent.JInduction.JCellSelf
import CombUnipotent.JInduction.JCellLines
import CombUnipotent.JInduction.JCellReach
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The actual column is the same subrepresentation throughout the double cell. -/
theorem verma_rank_equal (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ d)) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) : ∀ j ∈ Z.doubleCell P c lam u, (rankColumn (R.symmetric d) (v u)) = (rankColumn (R.symmetric d) (v j)) := by
  have := R.root_geometry.finite
  have hu := verma_cell_self Z P c lam u
  intro j hj
  exact rank_path_constant (I := ↥(Z.doubleCell P c lam u)) (R.symmetric d)
    (fun i => v i.val)
    (fun i => f i.val)
    (fun i => vermaElement Z P c lam ((Z.irreducible P c lam) i.val))
    (fun i => hv i.val i.property)
    (fun i => hf i.val i.property)
    (fun i x => hc i.val i.property x)
    (fun j k : ↥(Z.doubleCell P c lam u) =>
      edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j.val k.val ∨
      edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j.val k.val)
    (verma_cell_lines Z P c lam u d v f hl hr)
    ⟨u, hu⟩ ⟨j, hj⟩
    (verma_cell_reach Z P c lam u hu ⟨j, hj⟩)

end BMSZ.Counting.Continuation.AV.Standards
