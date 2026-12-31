import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.OrbitLayerRetract
import CombUnipotent.LeviExtension.OrbitLayerReduced

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- A section retraction and residue test suffice to lift a reduced basis. -/
theorem section_lift [Algebra A B] [Algebra S B] [Module A M] (K : Ideal B) (ha : K ≤ Module.annihilator B (B ⊗[A] M)) (ρ : B →+* S) (hl : Function.LeftInverse ρ (algebraMap S B)) (hk : K ≤ RingHom.ker ρ) [Module.Finite S (B ⧸ K)] (P : Ideal S) (hp : P ≤ Ideal.jacobson ⊥) (hr : ∀ x : (B ⧸ K), ∃ s : S, x - algebraMap S (B ⧸ K) s ∈ P • (⊤ : Submodule S (B ⧸ K))) (d : ℕ) (hb : Nonempty (Basis (Fin d) (B ⧸ K) ((B ⧸ K) ⊗[A] M))) :
    Nonempty (Basis (Fin d) S (B ⊗[A] M)) := by
  have hc : Function.Bijective (algebraMap S (B ⧸ K)) :=
    section_retract K ρ hl hk P hp hr
  exact section_reduced (M := M) K ha hc d hb

end BMSZ.Theory.LeviExtension.Effective
