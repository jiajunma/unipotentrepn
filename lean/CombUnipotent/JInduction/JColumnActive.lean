import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.First
import CombUnipotent.Annihilator.SimpleFamily
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JOccImage
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped ComplexConjugate Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The same simple element acts nontrivially on the leading column. -/
theorem verma_simple_column_active (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (d : ℕ) (v : ↥(Powers.space (E := B.h) ⊤ d)) (f : ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hf : f ≠ 0) (hc : ∀ x, (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) x = f x • v) : (rankColumn (R.symmetric d) v).toRepresentation.asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) ≠ 0 := by
  letI : Finite ↥R.weyl := R.root_geometry.finite
  let w : (rankColumn (R.symmetric d) v).toSubmodule :=
    ⟨v, by
      change v ∈ rankColumn (R.symmetric d) v
      exact rank_column_self (R.symmetric d) v⟩
  obtain ⟨z, hz⟩ := rank_column_hits_generator
    (P := R.symmetric d) (v := v) (ℓ := f) (hv := hv) (hl := hf)
    (c := vermaElement Z P c lam ((Z.irreducible P c lam) u))
    (hc := hc) (u := w) (hu := rfl)
  intro h
  have hz0 := congrArg (fun T => T z) h
  have hw : w = 0 := hz.symm.trans hz0
  apply hv
  have hwval := congrArg
    (fun t : ↥(rankColumn (R.symmetric d) v).toSubmodule => t.val) hw
  change v = 0 at hwval
  exact hwval

end BMSZ.Counting.Continuation.AV.Standards
