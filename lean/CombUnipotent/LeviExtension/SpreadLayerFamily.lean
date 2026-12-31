import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.SpreadLayerCompare

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- The same opening gives the section bases of all completed global layers including zero terms. -/
theorem spread_family [IsDomain D] [Algebra A D] (t : A) (I : Ideal A) [Algebra A B] [Algebra S B] [Algebra D (B ⧸ (I.map (algebraMap A B)))] [IsScalarTower A D (B ⧸ (I.map (algebraMap A B)))] (n : ℕ) (hs : (∃ i < n, 0 < componentRank D M t I i) → Function.Bijective (algebraMap S (B ⧸ (I.map (algebraMap A B))))) (hb : ∀ i < n, Nonempty (Basis (Fin (componentRank D M t I i)) (B ⧸ (I.map (algebraMap A B))) ((B ⧸ (I.map (algebraMap A B))) ⊗[D] (D ⊗[A] (Layer (QuotSMulTop t M) I i))))) :
    ∀ i < n, Nonempty (Basis (Fin (componentRank D M t I i)) S (B ⊗[A] (Layer (QuotSMulTop t M) I i))) := by
  intro i hi
  exact spread_compare (A := A) (D := D) (M := M) (S := S) (B := B) t I i
    (fun hp => hs ⟨i, hi, hp⟩) (hb i hi)

end BMSZ.Theory.LeviExtension.Effective
