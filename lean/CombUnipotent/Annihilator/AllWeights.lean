import CombUnipotent.Annihilator.SimplePresentation
import CombUnipotent.Annihilator.VermaTriangle
import CombUnipotent.Annihilator.VermaFamily

/-! # Classification at every weight and the remaining inputs to (3.4) -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y)

theorem label_surjective : Function.Surjective Z.label := by
  intro i
  obtain ⟨ν,hν⟩ := R.highest_quotient (Y.belongs i).2 (Y.simple i)
  exact ⟨ν,Y.distinct _ _ (R.unique_quotient (Z.quotient ν) hν)⟩

theorem classification_all (c : Central R) : Z.Classification c :=
  Z.classification c ⟨Z.label_injective R.lowered R.positive_cartan,Z.label_surjective⟩

theorem triangular_of_centre [Finite R.weyl] (hc : CentreTheorem R) : Z.Triangular :=
  fun ν _ ↦ Z.ordered_factors R.lowered R.positive_cartan hc Z.label_surjective ν

theorem standard_basis (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
    (g : RootGeometry R) (hc : CentreTheorem R) (ha : OrbitCharacters T)
    (ht : Z.TensorIdentity P) :
    Nonempty (StandardBasis (R := R) (Q := Q) (P.system c.χ lam) lam Z.verma) := by
  have := g.finite
  exact Z.eq_3_4 P c lam hc.2 T.invariantCharacters ht g
    (Z.classification_all c) (Z.triangular_of_centre hc) ha


end Standards
end BMSZ.Counting.Continuation.AV
