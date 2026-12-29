import CombUnipotent.Annihilator.CentreReduction
import CombUnipotent.Annihilator.TensorExistence
import CombUnipotent.Annihilator.OrbitCharacters

/-! # The centre criterion, finite length and Verma bases on the full parameter space -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}


namespace Flag.Roots
variable (R : B.Roots)

theorem full_existence : HighestExistence R :=
  R.highest_existence R.centre_orbits

theorem centre_input : BMSZ.LocalAssumptions.RootAndCentre R := ⟨R.centre_theorem⟩

theorem category_input : BMSZ.LocalAssumptions.HighestCategory R :=
  R.highest_category R.centre_orbits

/-- One label set and one set of Verma presentations for all admissible
lattices. The tensor family is the exhaustive finite skeleton at that lattice. -/
theorem common_realization :
    ∃ (I : Type) (Y : HighestLabels B I), FiniteHighest Y ∧
      Nonempty (Standards R Y) ∧
      ∃ P : ∀ Q : R.Lattice, Products (finiteFactors Q) Y.obj, ∀ Q, (P Q).ModuleLaw := by
  obtain ⟨I,Y,hy,hz⟩ := R.full_existence
  choose P hp using fun Q : R.Lattice ↦ (finiteFactors Q).products_law hy
  exact ⟨I,Y,hy,hz,P,hp⟩

end Flag.Roots

namespace Tensors
variable (T : Tensors Q)

theorem finite_input : BMSZ.LocalAssumptions.FiniteCharacters T :=
  ⟨T.orbit_characters⟩

end Tensors

namespace Standards
variable (Z : Standards R Y)

theorem triangular : Z.Triangular :=
  Z.triangular_centre R.centre_theorem

theorem highest_input : BMSZ.LocalAssumptions.HighestCharacters Z :=
  Z.highest_characters R.centre_theorem

variable (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

theorem basis_unconditional :
    Nonempty (StandardBasis (R := R) (Q := Q) (P.system c.χ lam) lam Z.verma) :=
  Z.verma_basis P c lam R.centre_theorem T.finite_input.orbits

include Z in
theorem regular_unconditional (q : Q.Q) (hr : R.RegularWeight (lam + q.val)) :
    Function.Bijective ((P.system c.χ lam).evaluation q) :=
  Z.evaluate_regular P c lam R.centre_theorem T.finite_input.orbits q hr

end Standards
end BMSZ.Counting.Continuation.AV
