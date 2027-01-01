import CombUnipotent.LeviExtension.SpreadLayerFamily
import CombUnipotent.LeviExtension.SpreadLayerOpen
import CombUnipotent.LeviExtension.SliceOpenRank
import CombUnipotent.LeviExtension.SliceBasis

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000

/-- One denominator works simultaneously for all compatible image charts. -/
theorem slice_denominator
    [IsNoetherianRing A] [Module.Finite A M]
    (P : Ideal A) [P.IsPrime]
    (t : A) (I : Ideal A) (n : ℕ) :
    ∃ r : A, r ∉ P ∧ ∀ (B S : Type) [CommRing B] [CommRing S] [Algebra A B] [Algebra S B],
      IsUnit (algebraMap A B r) →
      (∀ x ∈ P, algebraMap A (B ⧸ (I.map (algebraMap A B))) x = 0) →
      Function.Bijective (algebraMap S (B ⧸ (I.map (algebraMap A B)))) →
      ∀ i < n, Nonempty (Basis (Fin (componentRank (A ⧸ P) M t I i)) S (B ⊗[A] (Layer (QuotSMulTop t M) I i))) := by
  obtain ⟨r, hr, h⟩ := slice_open_rank (A := A) (M := M) P t I n
  refine ⟨r, hr, ?_⟩
  intro B S _ _ _ _ hr' hk hs
  exact slice_basis (A := A) (M := M) P t I n r h hr' hk hs

end BMSZ.Theory.LeviExtension.Effective
