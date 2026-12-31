import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.SpreadLayerSupport

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- A positive sum of multiplicities forces the image containment. -/
theorem spread_sum [IsDomain D] [Algebra A D] (t : A) (I : Ideal A) (n : ℕ) (H : Ideal A) (hk : H ≤ Module.annihilator A M) (hp : 0 < ∑ i ∈ Finset.range n, componentRank D M t I i) : H ≤ RingHom.ker (algebraMap A D) := by
  by_contra h
  have hzero : ∀ i ∈ Finset.range n, componentRank D M t I i = 0 := by
    intro i hi
    apply Nat.eq_zero_of_not_pos
    intro hpos
    exact h (spread_support t I i H hk hpos)
  rw [Finset.sum_eq_zero hzero] at hp
  exact lt_irrefl 0 hp

end BMSZ.Theory.LeviExtension.Effective
