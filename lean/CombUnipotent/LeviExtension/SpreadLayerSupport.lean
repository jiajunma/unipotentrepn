import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.SpreadLayerSpecial
import CombUnipotent.LeviExtension.SpreadLayerScalar
import CombUnipotent.LeviExtension.SpreadLayerDomain

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- The image equations vanish on any component carrying a positive special layer. -/
theorem spread_support [IsDomain D] [Algebra A D] (t : A) (I : Ideal A) (i : ℕ) (H : Ideal A) (hk : H ≤ Module.annihilator A M) (hp : 0 < componentRank D M t I i) :
    H ≤ RingHom.ker (algebraMap A D) := by
  intro x hx
  rw [RingHom.mem_ker]
  exact spread_domain (A := D) (M := D ⊗[A] Layer (QuotSMulTop t M) I i)
    (algebraMap A D x)
    (spread_scalar (A := A) (D := D) (M := Layer (QuotSMulTop t M) I i) x
      (spread_special (A := A) (M := M) t I i H hk hx))
    hp

end BMSZ.Theory.LeviExtension.Effective
