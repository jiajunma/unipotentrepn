import CombUnipotent.LeviExtension.SpreadLayerFamily
import CombUnipotent.LeviExtension.SpreadLayerOpen
import CombUnipotent.LeviExtension.SliceCoefficient
import CombUnipotent.LeviExtension.SliceUnit

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000

/-- A principal open gives all layer bases in the compatible chart. -/
theorem slice_basis
    (P : Ideal A) [P.IsPrime]
    (t : A) (I : Ideal A) (n : ℕ) (r : A)
    (h : ∀ (C : Type) [CommRing C] [Algebra (A ⧸ P) C],
      IsUnit (algebraMap (A ⧸ P) C (Ideal.Quotient.mk P r)) →
      ∀ i < n, Nonempty (Basis (Fin (componentRank (A ⧸ P) M t I i)) C
        (C ⊗[A ⧸ P] ((A ⧸ P) ⊗[A] (Layer (QuotSMulTop t M) I i)))))
    [Algebra A B] [Algebra S B]
    (hr : IsUnit (algebraMap A B r))
    (hk : ∀ x ∈ P, algebraMap A (B ⧸ (I.map (algebraMap A B))) x = 0)
    (hs : Function.Bijective (algebraMap S (B ⧸ (I.map (algebraMap A B))))) :
    ∀ i < n, Nonempty (Basis (Fin (componentRank (A ⧸ P) M t I i)) S (B ⊗[A] (Layer (QuotSMulTop t M) I i))) := by
  obtain ⟨a, ha⟩ := slice_coefficient (A := A)
    (C := B ⧸ (I.map (algebraMap A B))) P hk
  letI : Algebra (A ⧸ P) (B ⧸ (I.map (algebraMap A B))) := a
  letI : IsScalarTower A (A ⧸ P) (B ⧸ (I.map (algebraMap A B))) := ha
  have hr' : IsUnit (algebraMap (A ⧸ P) (B ⧸ (I.map (algebraMap A B)))
      (Ideal.Quotient.mk P r)) :=
    slice_unit (A := A) (B := B) (C := B ⧸ (I.map (algebraMap A B))) P r hr
  exact spread_family (A := A) (D := A ⧸ P) (M := M) (B := B) (S := S)
    t I n (fun _ => hs) (h (B ⧸ (I.map (algebraMap A B))) hr')

end BMSZ.Theory.LeviExtension.Effective
