import CombUnipotent.AC.ReesLatticeLie

/-! # All operators of the scaled Lie algebra on the compact lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open scoped Classical

variable {Y L : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] [AddCommGroup L] [Module ℂ L]
    (D : L →ₗ[ℂ] End Plane Y) {P : Submodule Plane Y} (hd : Preserves D P)

theorem lattice_part {a : End Plane Y} (ha : a ∈ part D) :
    ∃ b : part (latticeLie D hd), ∀ x : P, (b.val x).val = a x.val := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (rfl | rfl) | ⟨z,rfl⟩
    · exact ⟨⟨_,scalar_mem (latticeLie D hd) Columns.t⟩,fun _ ↦ rfl⟩
    · exact ⟨⟨_,scalar_mem (latticeLie D hd) Columns.s⟩,fun _ ↦ rfl⟩
    · exact ⟨⟨_,letter_mem (latticeLie D hd) z⟩,fun _ ↦ rfl⟩
  | algebraMap r => exact ⟨algebraMap ℂ _ r,fun _ ↦ rfl⟩
  | add a c _ _ ha hc =>
    obtain ⟨b,hb⟩ := ha
    obtain ⟨d,hd'⟩ := hc
    refine ⟨b+d,fun x ↦ ?_⟩
    change (b.val x).val + (d.val x).val = a x.val + c x.val
    rw [hb,hd']
  | mul a c _ _ ha hc =>
    obtain ⟨b,hb⟩ := ha
    obtain ⟨d,hd'⟩ := hc
    refine ⟨b*d,fun x ↦ ?_⟩
    change (b.val (d.val x)).val = a (c x.val)
    rw [hb,hd']

end BMSZ.AC.Rees
