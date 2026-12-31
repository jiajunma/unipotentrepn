import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.ParameterCompleteQuotient

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- An ideal killing an extended module may be imposed before taking its basis. -/
theorem section_quotient [Algebra A B] [Algebra S B] [Module A M] (K : Ideal B)
    (hk : K ≤ Module.annihilator B (B ⊗[A] M)) (d : ℕ)
    (hb : Nonempty (Basis (Fin d) S ((B ⧸ K) ⊗[A] M))) :
    Nonempty (Basis (Fin d) S (B ⊗[A] M)) := by
  obtain ⟨e⟩ := parameter_complete_quotient (M := M) (A := A) (B := B) (J := K) hk
  obtain ⟨b⟩ := hb
  exact ⟨b.map (e.restrictScalars S)⟩

end BMSZ.Theory.LeviExtension.Effective
