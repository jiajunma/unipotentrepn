import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.SpreadLayerFamily
import CombUnipotent.LeviExtension.SpreadLayerSupport

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- Only test the reduced section once the image equations are known to vanish on the component. -/
theorem spread_bridge [IsDomain D] [Algebra A D] (t : A) (I : Ideal A) [Algebra A B] [Algebra S B] [Algebra D (B ⧸ (I.map (algebraMap A B)))] [IsScalarTower A D (B ⧸ (I.map (algebraMap A B)))] (n : ℕ) (H : Ideal A) (hk : H ≤ Module.annihilator A M) (hs : H ≤ RingHom.ker (algebraMap A D) → Function.Bijective (algebraMap S (B ⧸ (I.map (algebraMap A B))))) (hb : ∀ i < n, Nonempty (Basis (Fin (componentRank D M t I i)) (B ⧸ (I.map (algebraMap A B))) ((B ⧸ (I.map (algebraMap A B))) ⊗[D] (D ⊗[A] (Layer (QuotSMulTop t M) I i))))) :
    ∀ i < n, Nonempty (Basis (Fin (componentRank D M t I i)) S (B ⊗[A] (Layer (QuotSMulTop t M) I i))) := by
  refine spread_family (D := D) (M := M) (B := B) (S := S) t I n ?_ hb
  intro hex
  apply hs
  obtain ⟨i, _, hp⟩ := hex
  exact spread_support (D := D) (M := M) t I i H hk hp

end BMSZ.Theory.LeviExtension.Effective
