import CombUnipotent.Annihilator.DirectLinkage
import CombUnipotent.Annihilator.AllWeights
import CombUnipotent.Annihilator.TopTensor
import CombUnipotent.Annihilator.RootGeometry

/-! # The integral orbit of a Verma constituent
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem factor_integral_orbit (c : Central R) (ho : CentreOrbits R) {ξ η : B.Weight}
    (hi : Z.label η ∈ Z.factors ξ) :
  ∃ w : R.integralGroup η, w.val.val η = ξ := by
  have e : c.χ ξ = c.χ η :=
    (Z.factor c ξ _ hi).unique ((Z.classification_all c).2 η) (Y.simple _).1
  obtain ⟨u, hu⟩ := (ho c η ξ).mp e.symm
  have hroot : u.val η - η ∈ R.rootLattice := by
    rw [hu, ← neg_sub]
    exact R.rootLattice.neg_mem (Z.linkage ξ η hi)
  exact ⟨⟨u, R.integral_of_root_difference η u hroot⟩, hu⟩

end BMSZ.Counting.Continuation.AV.Standards
