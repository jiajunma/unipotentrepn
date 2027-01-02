import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JSepBelow
import CombUnipotent.JInduction.JOccType
import CombUnipotent.JInduction.JSepOther
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JBasalModel

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Every other supported simple type is absent in all degrees through the common order. -/
theorem verma_cell_exclude (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) (hg : ∀ j ∈ Z.strictCell P c lam u, (Z.order P c lam u) < Z.order P c lam j) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) (hb : ∀ j ∈ Z.doubleCell P c lam u, (Z.order P c lam u) ≤ Z.order P c lam j) (U : Representation ℂ R.weyl X) (hU : U.IsIrreducible) (hu : (∃ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), U.asAlgebraHom a ≠ 0)) (hn : ¬ Nonempty (Representation.Equiv U (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation)) : ∀ e ≤ (Z.order P c lam u), finrank ℂ (U.IntertwiningMap (R.symmetric e)) = 0 := by
  intro e he
  rcases lt_or_eq_of_le he with hlt | heq
  · exact verma_supported_lower Z P c lam u hb hg U hU hu e hlt
  · subst e
    obtain ⟨_, ⟨hS, _⟩, i, _, q, _, hImage, _⟩ :=
      verma_cell_first_type Z P c lam u hG hg v f hv hf hc hl hr
    refine support_other
      (X := ↥(rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toSubmodule)
      (Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u))
      U hU hu (R.symmetric (Z.order P c lam u))
      (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation
      hS i q ?_ hn
    intro a ha
    have hmem : (R.symmetric (Z.order P c lam u)).asAlgebraHom a ∈
        Set.image (R.symmetric (Z.order P c lam u)).asAlgebraHom
          (Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) :
            Set (MonoidAlgebra ℂ R.weyl)) := ⟨a, ha, rfl⟩
    rw [hImage] at hmem
    exact hmem

end BMSZ.Counting.Continuation.AV.Standards
