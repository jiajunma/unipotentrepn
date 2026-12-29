import CombUnipotent.Annihilator.HighestSkeleton
import CombUnipotent.Annihilator.CharacterFaithful

/-! # Uniqueness of constituents by comparing generalized weight multiplicities -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}

variable {I : Type} {Y : HighestLabels B I}

theorem Flag.cartan_finite (B : Flag D) (M : Fibre D.U) (h : B.LocallyFinite M) :
    B.CartanFinite M := by
  intro x
  obtain ⟨W,hw,hx,hs⟩ := h x
  exact ⟨W,Module.Finite.of_fg hw,hx,fun H ↦ hs ⟨H.val,B.le H.prop⟩⟩

theorem class_perm {l m : List I} (h : classOf l = classOf m) : l.Perm m := by
  apply List.perm_iff_count.mpr
  intro i
  have hc := congrArg (fun v ↦ (irrBasis I).repr v i) h
  simp only [classOf,counted] at hc
  exact Nat.cast_injective (R := ℂ) hc

namespace Standards
variable {R : B.Roots} (Z : Standards R Y) {M : Fibre D.U}

include Z in
theorem composition_profile (hm : B.LocallyFinite M) {l : List I}
    (h : Series M Y.obj ⊤ l) (μ : B.Weight) :
    R.character Y (classOf l) μ = finrank ℂ (B.general M (⇑(μ-R.rho))) := by
  have he := (Flag.general_series (B.cartan_finite M hm) Z.simple_discrete (μ-R.rho) h).2
  rw [top_inf_eq] at he
  rw [R.character_class,he]

include Z in
theorem unique_series (hm : B.LocallyFinite M) {l m : List I}
    (h : Series M Y.obj ⊤ l) (k : Series M Y.obj ⊤ m) : l.Perm m := by
  apply class_perm
  apply Z.faithful_character
  exact funext fun μ ↦ (Z.composition_profile hm h μ).trans (Z.composition_profile hm k μ).symm

end Standards

theorem Flag.Roots.finite_of_series (R : B.Roots)
    (h : ∀ M : Fibre D.U, B.Rep M → ∃ l, Series M Y.obj ⊤ l) :
    FiniteHighest Y := by
  obtain ⟨Z⟩ := R.presentations Y (fun ν ↦ h _ (R.presented_belongs ν))
  exact ⟨h,fun _ hm _ _ ↦ Z.unique_series hm.2⟩

end BMSZ.Counting.Continuation.AV
