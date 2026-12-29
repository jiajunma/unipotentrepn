import CombUnipotent.LeviExtension.EffectiveSpan
import CombUnipotent.LeviExtension.MeanCovariance
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Descent of a finite span by the compact Levi mean -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open Submodule BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
variable {G S U V : Type} [Group G] [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
  [Module S U] [IsScalarTower ℂ S U] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {s : Cover G Q}

theorem descend_span (hs : ClassicalCover s) {H : Subgroup G}
    (hl : levi s E ⊓ s.realCompact ≤ H) (D : H → End ℂ U) (hi : ∀ h, Function.Injective (D h))
    {T : Subalgebra ℂ (G → S)}
    (ho : ∀ a ∈ orbitAlgebra s (grading hE), promote G S a ∈ T)
    (W : Submodule T (G → U)) (hw : ∀ y ∈ W, ∀ k (h : H), y (k * h.val) = D h (y k))
    {x : G → U} (hx : ∀ k (h : H), x (k * h.val) = D h (x k))
    (h : x ∈ span (CoverRing.ring s) (W : Set (G → U))) : x ∈ W := by
  obtain ⟨b,hb⟩ := (Finsupp.mem_span_iff_linearCombination _ _ _).mp h
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at hb
  obtain ⟨p,hp,he⟩ := covariant_relation hE hs hl D hi x hx b.support
    (fun i ↦ (b i).val) (fun i _ ↦ (b i).property)
    (fun i ↦ i.val) (fun i _ ↦ hw _ i.property) (by
      intro k
      have hk := congrFun hb.symm k
      rw [Finset.sum_apply] at hk
      exact hk)
  have hx' : x = ∑ i ∈ b.support, p i • i.val := by
    funext k
    rw [Finset.sum_apply]
    exact he k
  rw [hx']
  refine W.sum_mem fun i h ↦ ?_
  rw [← promote_smul (S := S)]
  exact W.smul_mem (⟨_,ho _ (hp i h)⟩ : T) i.property

end BMSZ.Theory.LeviExtension.Effective
