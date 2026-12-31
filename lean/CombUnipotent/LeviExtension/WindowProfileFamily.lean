import CombUnipotent.LeviExtension.WindowProfileSpace
import CombUnipotent.LeviExtension.WindowProfileSum

/-! # Put the matrix coefficients of chosen vectors from a finite family into a single finite translation invariant space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K ι : Type} [Group K] [TopologicalSpace K] [Finite ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (r : ∀ i, K →* End ℂ (V i)) (x : ∀ i, V i)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Put the matrix coefficients of chosen vectors from a finite family into a single finite translation invariant space. -/
theorem window_profile_family
    (hf : ∀ i, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K ↦ r i k (x i))))
    (hc : ∀ i, ∀ l : Dual ℂ (V i), Continuous (fun k ↦ l (r i k (x i)))) :
    ∃ W : Submodule ℂ (K → ℂ), FiniteDimensional ℂ W ∧
      (∀ h : K, ∀ f ∈ W, (fun g ↦ f (h * g)) ∈ W) ∧ (∀ f ∈ W, Continuous f) ∧
      (∀ i, ∀ l : Dual ℂ (V i), (fun k ↦ l (r i k (x i))) ∈ W) := by
  choose W hW using fun i => window_profile_space (r i) (x i) (hf i) (hc i)
  obtain ⟨S, hS, hSt, hSc, hWS⟩ :=
    window_profile_sum W (fun i => (hW i).1) (fun i => (hW i).2.1)
      (fun i => (hW i).2.2.1)
  refine ⟨S, hS, hSt, hSc, ?_⟩
  intro i l
  exact hWS i ((hW i).2.2.2 l)

end BMSZ.Theory.LeviExtension.CompactBase
