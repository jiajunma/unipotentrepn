import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.JDualSimple
import CombUnipotent.JInduction.JDualWitness
import CombUnipotent.JInduction.JDualVector
import CombUnipotent.JInduction.JSepExclude
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The dual of any other right constituent of the span has zero multiplicity through the leading degree. -/
theorem verma_right_dual_exclude (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) (hg : ∀ j ∈ Z.strictCell P c lam u, (Z.order P c lam u) < Z.order P c lam j) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) (hb : ∀ j ∈ Z.doubleCell P c lam u, (Z.order P c lam u) ≤ Z.order P c lam j) [FiniteDimensional ℂ X] (U : Representation ℂ R.weyl X) (hU : U.IsIrreducible) (i : Representation.IntertwiningMap (U.comp (R.integralGroup lam).subtype) (rightAction P c lam)) (hi : i ≠ 0) (him : ∀ x, i x ∈ Z.doubleSpan P c lam u) (hn : ¬ Nonempty (Representation.Equiv U.dual (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation)) : ∀ e ≤ (Z.order P c lam u), finrank ℂ (U.dual.IntertwiningMap (R.symmetric e)) = 0 := by
  obtain ⟨q, hq, hd⟩ := verma_right_dual_witness Z P c lam hG U hU i hi
  obtain ⟨x, hx⟩ := right_dual_vector U hU
  refine verma_cell_exclude Z P c lam u hG hg v f hv hf hc hl hr hb U.dual
    (right_dual_simple U hU) ?_ hn
  exact ⟨vermaElement Z P c lam (i x), ⟨i x, him x, rfl⟩, hd x hx⟩

end BMSZ.Counting.Continuation.AV.Standards
