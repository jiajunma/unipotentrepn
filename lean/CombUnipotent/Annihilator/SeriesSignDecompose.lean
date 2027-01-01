import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Separate a chosen factor of the monomial. -/
theorem cube_decompose (A : Finset ι) (s : ι → Bool) (i : ι) (hi : i ∈ A) :
    cubeWord A s = cubeSign s i * cubeWord (A.erase i) s := by
  unfold cubeWord
  exact (Finset.mul_prod_erase A (cubeSign s) hi).symm

end BMSZ.Counting.Continuation.AV.Packet
