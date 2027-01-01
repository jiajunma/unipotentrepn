import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- The joint action sends scalars to scalar endomorphisms. -/
theorem ordered_scalar (X : ι → HCModule S) (r : ℂ) :
    jointTuple X (algebraMap ℂ S.PairAlgebra r) =
      r • (1 : ∀ i, Module.End ℂ (X i).M.V) := by
  funext i
  change (X i).joint.d (algebraMap ℂ S.PairAlgebra r) =
    r • (1 : Module.End ℂ (X i).joint.V)
  exact ((X i).joint.d.commutes r).trans (Algebra.algebraMap_eq_smul_one r)

end BMSZ.Counting.Continuation.AV.Packet
