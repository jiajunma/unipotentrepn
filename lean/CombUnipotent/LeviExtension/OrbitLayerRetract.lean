import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.OrbitLayerScalar
import CombUnipotent.LeviExtension.OrbitLayerBijective

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- Identify the reduced orbit chart by a section retraction and the residue test. -/
theorem section_retract [Algebra S B] (K : Ideal B) (ρ : B →+* S) (hl : Function.LeftInverse ρ (algebraMap S B)) (hk : K ≤ RingHom.ker ρ) [Module.Finite S (B ⧸ K)] (P : Ideal S) (hp : P ≤ Ideal.jacobson ⊥) (hr : ∀ x : (B ⧸ K), ∃ s : S, x - algebraMap S (B ⧸ K) s ∈ P • (⊤ : Submodule S (B ⧸ K))) :
    Function.Bijective (algebraMap S (B ⧸ K)) := by
  exact section_bijective K (section_scalar K ρ hl hk) P hp hr

end BMSZ.Theory.LeviExtension.Effective
