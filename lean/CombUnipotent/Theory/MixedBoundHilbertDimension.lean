import CombUnipotent.Theory.MixedBoundHilbertSymbol

/-! # The degree of a leading symbol counts the new independent words -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) (n : ℕ)


theorem quotient_dimension {V : Type} [AddCommGroup V] [Module ℂ V]
    {U W : Submodule ℂ V} [Module.Finite ℂ W] (hw : U ≤ W) :
    finrank ℂ (W.map U.mkQ) + finrank ℂ U = finrank ℂ W := by
  have h := (U.mkQ.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,ker_mkQ] at h
  let e : (U.comap W.subtype) ≃ₗ[ℂ] U :=
    { toFun := fun x ↦ ⟨x.val.val,x.prop⟩
      invFun := fun y ↦ ⟨⟨y.val,hw y.prop⟩,y.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rwa [e.finrank_eq] at h

theorem preceding_le : preceding B I n ≤ image I B.V n :=
  map_mono ((filtration B).mono (Nat.le_succ n))

abbrev principal_space := LinearMap.range (principal B I n)

theorem symbol_dimension :
    finrank ℂ (principal_space B I n) + finrank ℂ (preceding B I n) = size I B.V n := by
  let t := (preceding B I n).mkQ.comp ((space I).mkQ.domRestrict (B.V ^ n))
  have h : (principal B I n).ker = t.ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,principal_zero]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  have := Module.Finite.of_fg (B.fg.pow n)
  have hp := (principal B I n).finrank_range_add_finrank_ker
  rw [h,← t.finrank_range_add_finrank_ker] at hp
  have hr := add_right_cancel hp
  have he : t.range = (image I B.V n).map (preceding B I n).mkQ := by
    unfold t
    rw [LinearMap.range_comp,LinearMap.range_domRestrict]
    rfl
  have := finite I B.fg n
  rw [principal_space,hr,he]
  exact quotient_dimension (preceding_le B I n)

end BMSZ.Theory.MixedBound
