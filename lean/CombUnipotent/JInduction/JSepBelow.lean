import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JSepVanish
import CombUnipotent.JInduction.JSepKernel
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

/-- Every supported simple type has zero multiplicity below the chosen order. -/
theorem verma_supported_lower (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hb : ∀ j ∈ Z.doubleCell P c lam u, (Z.order P c lam u) ≤ Z.order P c lam j) (hg : ∀ j ∈ Z.strictCell P c lam u, (Z.order P c lam u) < Z.order P c lam j) (U : Representation ℂ R.weyl X) (hU : U.IsIrreducible) (hu : (∃ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), U.asAlgebraHom a ≠ 0)) (e : ℕ) (he : e < (Z.order P c lam u)) : finrank ℂ (U.IntertwiningMap (R.symmetric e)) = 0 := by
  refine support_killed (Submodule.map (vermaElement Z P c lam)
    (Z.doubleSpan P c lam u)) U hU hu (R.symmetric e) ?_
  intro a ha
  have h := verma_principal_lower_kernel Z P c lam u hb hg e he ha
  exact LinearMap.mem_ker.mp h

end BMSZ.Counting.Continuation.AV.Standards
