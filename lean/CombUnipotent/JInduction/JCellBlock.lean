import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JDoubleBlock
import CombUnipotent.JInduction.JCellReach
import CombUnipotent.JInduction.JCellSum
import CombUnipotent.JInduction.JCellZero
import CombUnipotent.JInduction.JCellLeft
import CombUnipotent.JInduction.JCellRight
import CombUnipotent.JInduction.JCellLines
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The principal algebra image is the exact supported block in every degree satisfying the tests. -/
theorem verma_homogeneous_block (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hu : u ∈ Z.doubleCell P c lam u) (hG : R.integralGroup lam = ⊤) (d : ℕ) (hg : ∀ j ∈ Z.strictCell P c lam u, d < Z.order P c lam j) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ d)) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) : ∃ i : (rankColumn (R.symmetric d) (v u)).toRepresentation.IntertwiningMap (R.symmetric d), (∀ z, i z = z.val) ∧ (∃ q : (R.symmetric d).IntertwiningMap (rankColumn (R.symmetric d) (v u)).toRepresentation, q.toLinearMap.comp i.toLinearMap = LinearMap.id ∧ Set.image (R.symmetric d).asAlgebraHom (Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) : Set (MonoidAlgebra ℂ R.weyl)) = Set.range (fun B : Module.End ℂ (rankColumn (R.symmetric d) (v u)).toSubmodule => i.toLinearMap.comp (B.comp q.toLinearMap)) ∧ (∀ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), (R.symmetric d).asAlgebraHom a = 0 ↔ (rankColumn (R.symmetric d) (v u)).toRepresentation.asAlgebraHom a = 0)) := by
  have := R.root_geometry.finite
  letI : Fintype R.weyl := Fintype.ofFinite _
  have := Powers.finite (E := B.h) ⊤ d
  exact BMSZ.Counting.JInduction.rank_path_block
    (I := ↥(Z.doubleCell P c lam u))
    (R.symmetric d)
    (fun j => v j.val)
    (fun j => f j.val)
    (fun j => vermaElement Z P c lam ((Z.irreducible P c lam) j.val))
    (fun j => hv j.val j.property)
    (fun j => hf j.val j.property)
    (fun j x => hc j.val j.property x)
    (fun j k : ↥(Z.doubleCell P c lam u) =>
      edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
          (Z.irreducible P c lam) j.val k.val ∨
        edge (V := Coh (P.system c.χ lam)) (rightAction P c lam)
          (Z.irreducible P c lam) j.val k.val)
    (verma_cell_lines Z P c lam u d v f hl hr)
    (⟨u, hu⟩ : ↥(Z.doubleCell P c lam u))
    (verma_cell_reach Z P c lam u hu)
    (Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u))
    (Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u))
    (verma_cell_sum Z P c lam u)
    (verma_strict_vanish Z P c lam u d hg)
    (verma_principal_left_mul Z P c lam u)
    (verma_principal_right_mul Z P c lam u hG)

end BMSZ.Counting.Continuation.AV.Standards
