import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.ParameterCompleteQuotient
import CombUnipotent.LeviExtension.OrbitLayerAnnihilator
import CombUnipotent.LeviExtension.SpreadLayerEmpty

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- When the reduced basis is empty the corresponding completed layer vanishes. -/
theorem spread_reduced_zero [Algebra A B] [Algebra S B] (t : A) (I : Ideal A) (i : ℕ)
    (hb : Nonempty (Basis (Fin 0) (B ⧸ (I.map (algebraMap A B)))
      ((B ⧸ (I.map (algebraMap A B))) ⊗[A] (Layer (QuotSMulTop t M) I i)))) :
    Subsingleton (B ⊗[A] (Layer (QuotSMulTop t M) I i)) := by
  haveI : Subsingleton ((B ⧸ (I.map (algebraMap A B))) ⊗[A] (Layer (QuotSMulTop t M) I i)) :=
    spread_empty (A := B ⧸ (I.map (algebraMap A B))) hb
  rcases parameter_complete_quotient (A := A) (B := B)
      (M := Layer (QuotSMulTop t M) I i) (J := I.map (algebraMap A B))
      (section_annihilator (B := B) (M := M) t I i) with ⟨e⟩
  exact ⟨fun x y => e.symm.injective (Subsingleton.elim _ _)⟩

end BMSZ.Theory.LeviExtension.Effective
