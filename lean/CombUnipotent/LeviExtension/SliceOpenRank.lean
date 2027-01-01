import CombUnipotent.LeviExtension.SpreadLayerFamily
import CombUnipotent.LeviExtension.SpreadLayerOpen

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000

/-- Lift the simultaneous open denominator to an ambient polynomial. -/
theorem slice_open_rank
    [IsNoetherianRing A] [Module.Finite A M]
    (P : Ideal A) [P.IsPrime]
    (t : A) (I : Ideal A) (n : ℕ) :
    ∃ r : A, r ∉ P ∧ ∀ (C : Type) [CommRing C] [Algebra (A ⧸ P) C],
      IsUnit (algebraMap (A ⧸ P) C (Ideal.Quotient.mk P r)) →
      ∀ i < n, Nonempty (Basis (Fin (componentRank (A ⧸ P) M t I i)) C
        (C ⊗[A ⧸ P] ((A ⧸ P) ⊗[A] (Layer (QuotSMulTop t M) I i)))) := by
  obtain ⟨s, hs, h⟩ :=
    spread_open (A := A) (D := A ⧸ P) (M := M) t I n
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨r, ?_, ?_⟩
  · intro hrP
    apply hs
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hrP
  · intro C _ _ hC
    exact h C hC

end BMSZ.Theory.LeviExtension.Effective
