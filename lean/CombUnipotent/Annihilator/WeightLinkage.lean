import CombUnipotent.Annihilator.NegativeSpan
import CombUnipotent.Annihilator.WeightOrder
import CombUnipotent.Annihilator.Multiplicities

/-! # Linkage modulo the root lattice from negative generation -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Standards
variable {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem label_le (h : R.Lowered) (ν μ : B.Weight) (he : Z.label μ ∈ Z.factors ν) :
    ∃ m, ν-μ = R.total m := by
  obtain ⟨κ,b,p,hb,_⟩ := R.weight_basis h (v := Z.generator ν)
    (M := Z.obj ν) (ν := ν) ⟨(Z.kernel ν).symm.le,Z.cyclic ν⟩
  obtain ⟨v,hn,hv,_⟩ := (Z.quotient μ).2
  obtain ⟨i,hi⟩ := Flag.series_occurrence hb _ (Z.series ν) _ he v (R.highest_weight hv) hn
  refine ⟨R.counts (p i),?_⟩
  change ν-R.rho-R.total (R.counts (p i)) = μ-R.rho at hi
  rw [show ν-μ = ν-R.rho-(μ-R.rho) by abel,← hi,sub_sub_cancel]

theorem linkage_of_lowered (h : R.Lowered) : Z.Linkage := by
  intro ν μ he
  obtain ⟨m,hm⟩ := Z.label_le h ν μ he
  rw [← neg_sub,hm]
  exact R.rootLattice.neg_mem (R.total_lattice m)

theorem linkage : Z.Linkage := Z.linkage_of_lowered R.lowered

end Standards
end BMSZ.Counting.Continuation.AV
