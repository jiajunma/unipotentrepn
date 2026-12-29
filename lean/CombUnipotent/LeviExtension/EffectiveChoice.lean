import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Choosing generators from a specified space of regular functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open Submodule
variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
  [Module S U] [IsScalarTower ℂ S U] (A : Subalgebra ℂ (G → ℂ)) (T : Subalgebra ℂ (G → S))

theorem finite_choice [Module.Finite S U] (ha : Algebra.FiniteType ℂ A)
    (ht : Algebra.FiniteType ℂ T) (hc : ∀ a, Function.const G a ∈ combined A T)
    (F : Set (G → U)) (hf : F ⊆ regular A U) :
    ∃ s : Finset (G → U), ↑s ⊆ F ∧ span (combined A T) F = span (combined A T) (↑s : Set (G → U)) := by
  have : IsNoetherianRing (combined A T) := combined_noetherian A T ha ht
  have hn := isNoetherian_of_fg_of_noetherian _ (constants_fg (U := U) (combined A T) hc)
  apply (fg_span_iff_fg_span_finset_subset _).mp
  apply isNoetherian_submodule.mp hn
  exact span_le.mpr fun _ hx ↦ regular_subset A T (fun u ↦ subset_span (Set.mem_range_self u)) (hf hx)

end BMSZ.Theory.LeviExtension.Effective
