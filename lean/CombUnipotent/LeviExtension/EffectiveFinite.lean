import CombUnipotent.LeviExtension.EffectiveMean
import CombUnipotent.LeviExtension.EffectiveChoice

/-! # Finiteness over any total algebra recovering the orbit and the source -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open Submodule BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
variable {G S U V : Type} [Group G] [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
  [Module S U] [IsScalarTower ℂ S U] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {s : Cover G Q}

theorem finite_of_recovery [Module.Finite S U] (hs : ClassicalCover s) {H : Subgroup G}
    (hl : levi s E ⊓ s.realCompact ≤ H) (D : H → End ℂ U) (hi : ∀ h, Function.Injective (D h))
    {T : Subalgebra ℂ (G → S)} (ht : Algebra.FiniteType ℂ T)
    (hc : ∀ a, Function.const G a ∈ combined (CoverRing.ring s) T)
    (ho : ∀ a ∈ orbitAlgebra s (grading hE), promote G S a ∈ T)
    (F : Submodule T (G → U)) (hf : (F : Set (G → U)) ⊆ regular (CoverRing.ring s) U)
    (hw : ∀ y ∈ F, ∀ k (h : H), y (k * h.val) = D h (y k)) :
    Module.Finite T F := by
  obtain ⟨r,hr,hg⟩ := finite_choice _ T (CoverRing.finite s) ht hc _ hf
  have hw' : span T (r : Set (G → U)) ≤ F := span_le.mpr hr
  apply Module.Finite.of_fg
  refine ⟨r,le_antisymm hw' ?_⟩
  intro x hx
  have hm : x ∈ span (combined (CoverRing.ring s) T) (F : Set (G → U)) := subset_span hx
  rw [hg] at hm
  exact descend_span hE hs hl D hi ho _ (fun y hy ↦ hw y (hw' hy)) (hw x hx)
    (combined_span _ _ _ hm)

end BMSZ.Theory.LeviExtension.Effective
