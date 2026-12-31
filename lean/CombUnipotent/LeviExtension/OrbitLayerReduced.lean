import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.OrbitLayerBasis
import CombUnipotent.LeviExtension.OrbitLayerQuotient

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- Recover a completed basis from a basis over the reduced orbit quotient. -/
theorem section_reduced [Algebra A B] [Algebra S B] [Module A M] (K : Ideal B) (hk : K ≤ Module.annihilator B (B ⊗[A] M)) (hc : Function.Bijective (algebraMap S (B ⧸ K))) (d : ℕ) (hb : Nonempty (Basis (Fin d) (B ⧸ K) ((B ⧸ K) ⊗[A] M))) : Nonempty (Basis (Fin d) S (B ⊗[A] M)) := by
  apply section_quotient (A := A) (B := B) (S := S) (M := M) K hk d
  exact section_basis (S := S) (C := B ⧸ K) (M := (B ⧸ K) ⊗[A] M) hc d hb

end BMSZ.Theory.LeviExtension.Effective
