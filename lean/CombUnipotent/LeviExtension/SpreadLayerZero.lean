import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.OrbitLayerComponent
import CombUnipotent.LeviExtension.OrbitLayerZero
import CombUnipotent.LeviExtension.SpreadLayerReducedZero

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- An empty component basis produces the completed zero basis without identifying the section. -/
theorem spread_zero [IsDomain D] [Algebra A D] (t : A) (I : Ideal A) [Algebra A B]
    [Algebra S B] [Algebra D (B ⧸ (I.map (algebraMap A B)))]
    [IsScalarTower A D (B ⧸ (I.map (algebraMap A B)))] (i : ℕ)
    (hz : componentRank D M t I i = 0)
    (hb : Nonempty (Basis (Fin (componentRank D M t I i))
      (B ⧸ (I.map (algebraMap A B)))
      ((B ⧸ (I.map (algebraMap A B))) ⊗[D] (D ⊗[A] (Layer (QuotSMulTop t M) I i))))) :
    Nonempty (Basis (Fin (componentRank D M t I i)) S
      (B ⊗[A] (Layer (QuotSMulTop t M) I i))) := by
  have h := section_component (A := A) (D := D)
    (C := B ⧸ (I.map (algebraMap A B)))
    (M := Layer (QuotSMulTop t M) I i)
    (componentRank D M t I i) hb
  rw [hz] at h
  letI : Subsingleton (B ⊗[A] (Layer (QuotSMulTop t M) I i)) :=
    spread_reduced_zero (S := S) (B := B) (M := M) t I i h
  rw [hz]
  exact section_zero

end BMSZ.Theory.LeviExtension.Effective
