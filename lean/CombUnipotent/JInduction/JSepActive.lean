import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JSepMember
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JOccImage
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

/-- A nonzero rank-one coefficient acts nontrivially on its generated column. -/
theorem verma_column_supported (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ) (v : ↥(Powers.space (E := B.h) ⊤ d)) (f : ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hf : f ≠ 0) (hc : ∀ x, (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) x = f x • v) : (∃ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), (rankColumn (R.symmetric d) v).toRepresentation.asAlgebraHom a ≠ 0) := by
  have := R.root_geometry.finite
  let w : (rankColumn (R.symmetric d) v).toSubmodule :=
    ⟨v, rank_column_self (R.symmetric d) v⟩
  obtain ⟨z, hz⟩ :=
    rank_column_hits_generator (R.symmetric d) v f hv hf
      (vermaElement Z P c lam ((Z.irreducible P c lam) u)) hc w rfl
  refine ⟨vermaElement Z P c lam ((Z.irreducible P c lam) u),
    verma_principal_mem Z P c lam u, ?_⟩
  intro h
  have hz' := hz
  rw [h] at hz'
  have hval := congrArg (fun t => t.1) hz'
  apply hv
  simpa [w] using hval.symm

end BMSZ.Counting.Continuation.AV.Standards
