import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.OrbitLayerOpen
import CombUnipotent.LeviExtension.SpreadLayerZero

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- The actual orbit section is needed only on positive layers. -/
theorem spread_compare [IsDomain D] [Algebra A D] (t : A) (I : Ideal A)
    [Algebra A B] [Algebra S B]
    [Algebra D (B ⧸ (I.map (algebraMap A B)))]
    [IsScalarTower A D (B ⧸ (I.map (algebraMap A B)))] (i : ℕ)
    (hs : 0 < componentRank D M t I i →
      Function.Bijective (algebraMap S (B ⧸ (I.map (algebraMap A B)))))
    (hb : Nonempty (Basis (Fin (componentRank D M t I i)) (B ⧸ (I.map (algebraMap A B)))
      ((B ⧸ (I.map (algebraMap A B))) ⊗[D] (D ⊗[A] (Layer (QuotSMulTop t M) I i))))) :
    Nonempty (Basis (Fin (componentRank D M t I i)) S
      (B ⊗[A] (Layer (QuotSMulTop t M) I i))) := by
  by_cases hp : 0 < componentRank D M t I i
  · exact section_open (A := A) (S := S) (B := B) (D := D) (M := M) t I i (hs hp) (componentRank D M t I i) hb
  · exact spread_zero (A := A) (D := D) (M := M) (B := B) (S := S) t I i (Nat.eq_zero_of_not_pos hp) hb

end BMSZ.Theory.LeviExtension.Effective
