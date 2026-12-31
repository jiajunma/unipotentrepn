import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.FreeLayerRanks
import CombUnipotent.LeviExtension.SpreadLayerPresentation

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- One nonempty principal open computes all the global special layers after base change. -/
theorem spread_open [IsDomain D] [Algebra A D] [IsNoetherianRing A] [IsNoetherianRing D] [Module.Finite A M] (t : A) (I : Ideal A) (n : ℕ) :
    ∃ r : D, r ≠ 0 ∧ ∀ (C : Type) [CommRing C] [Algebra D C], IsUnit (algebraMap D C r) → ∀ i < n, Nonempty (Basis (Fin (componentRank D M t I i)) C (C ⊗[D] (D ⊗[A] (Layer (QuotSMulTop t M) I i)))) := by
  let P : Fin n → Type := fun j =>
    D ⊗[A] (Layer (QuotSMulTop t M) I j.val)
  letI hp : ∀ j : Fin n, Module.FinitePresentation D (P j) := fun j => by
    dsimp [P]
    exact spread_presentation (A := A) (D := D) (M := M) t I j.val
  obtain ⟨r, hr, hb⟩ := generic_ranks (A := D) (n := n) P
  refine ⟨r, hr, ?_⟩
  intro C _ _ hu i hi
  exact hb C hu ⟨i, hi⟩

end BMSZ.Theory.LeviExtension.Effective
