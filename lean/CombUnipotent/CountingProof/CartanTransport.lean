import CombUnipotent.CountingProof.CartanPair

/-! # Transport of induced multiplicities under a change of paired coordinates -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

open Representation
variable [Fintype I]

/-- The character is still (8.2) on the abstract group. The embedding
here takes the imaginary roots to differences on the paired coordinates. -/
def intoStar (I : Type) [Fintype I] : H I →* even (Doubled I) :=
  (intoEven I).comp (reorder I).toMonoidHom

theorem intoStar_apply (h : H I) :
    (intoStar I h).val = alternate I * h.val * (alternate I)⁻¹ := rfl

omit [Fintype I] in
theorem reorder_twice (h : H I) : reorder I (reorder I h) = h :=
  (reorder I).left_inv h

theorem star_eq {T : Type} [AddCommGroup T] [Module ℂ T]
    (ρ : Representation ℂ (even (Doubled I)) T) :
    inducedMultiplicity (intoStar I) eta ρ = inducedMultiplicity (intoEven I) etaStar ρ := by
  rw [inducedMultiplicity_eq,inducedMultiplicity_eq]
  refine congrArg (fun S : Submodule ℂ T ↦ Module.finrank ℂ S) ?_
  apply Submodule.ext
  intro v
  constructor
  · intro hv h
    have he := hv (reorder I h)
    change ρ (intoEven I (reorder I (reorder I h))) v = _ at he
    rw [reorder_twice] at he
    exact he
  · intro hv h
    have he := hv (reorder I h)
    change _ = eta (reorder I (reorder I h)) • v at he
    rw [reorder_twice] at he
    exact he

namespace Metric

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Perm I) V} (M : Metric ρ)

def shifted (I : Type) [Fintype I] (a : ℂ) := parity (alternate I) * a

theorem shifted_twice (I : Type) [Fintype I] (a : ℂ) : shifted I (shifted I a) = a := by
  rw [shifted,shifted,← mul_assoc,parity_sq,one_mul]

theorem star_line {F : model ρ ρ} {a : ℂ} (hf : F ∈ M.part a)
    (he : ∀ h : H I, action ρ ρ h.val F = eta h • F) :
    action ρ ρ (alternate I) F ∈ M.part (shifted I a) ∧
    ∀ h : H I, action ρ ρ (intoStar I h).val (action ρ ρ (alternate I) F) =
      eta h • action ρ ρ (alternate I) F := by
  refine ⟨M.part_action hf _,fun h ↦ ?_⟩
  rw [← mul_apply_eq_comp,← map_mul,intoStar_apply,inv_mul_cancel_right,
    map_mul,mul_apply_eq_comp,he,map_smul]

theorem unstar_line {F : model ρ ρ} {a : ℂ} (hf : F ∈ M.part (shifted I a))
    (he : ∀ h : H I, action ρ ρ (intoStar I h).val F = eta h • F) :
    action ρ ρ (alternate I) F ∈ M.part a ∧
    ∀ h : H I, action ρ ρ h.val (action ρ ρ (alternate I) F) =
      eta h • action ρ ρ (alternate I) F := by
  have ha : action ρ ρ (alternate I) F ∈ M.part (shifted I (shifted I a)) :=
    M.part_action hf _
  rw [shifted_twice] at ha
  refine ⟨ha,fun h ↦ ?_⟩
  have e : h.val * alternate I = alternate I * (intoStar I h).val := by
    rw [intoStar_apply,alternate_inv,← mul_assoc,← mul_assoc,alternate_sq,one_mul]
  rw [← mul_apply_eq_comp,← map_mul,e,map_mul,mul_apply_eq_comp,he,map_smul]

def transport (a : ℂ) :
    characterSpace (V := M.part a) eta ((M.summand a).comp (intoEven I)) ≃ₗ[ℂ]
    characterSpace (V := M.part (shifted I a)) eta
      ((M.summand (shifted I a)).comp (intoStar I)) where
  toFun F :=
    let h := M.star_line F.val.prop (fun k ↦ congrArg Subtype.val (F.prop k))
    ⟨⟨_,h.1⟩,fun k ↦ Subtype.ext (h.2 k)⟩
  invFun F :=
    let h := M.unstar_line F.val.prop (fun k ↦ congrArg Subtype.val (F.prop k))
    ⟨⟨_,h.1⟩,fun k ↦ Subtype.ext (h.2 k)⟩
  map_add' X Y := Subtype.ext (Subtype.ext (map_add _ _ _))
  map_smul' c X := Subtype.ext (Subtype.ext (map_smul _ _ _))
  left_inv X := Subtype.ext (Subtype.ext (by
    simpa only [alternate_inv] using rep_cancel (action ρ ρ) (alternate I) X.val.val))
  right_inv X := Subtype.ext (Subtype.ext (by
    simpa only [alternate_inv] using rep_cancel (action ρ ρ) (alternate I) X.val.val))

theorem shifted_multiplicity (a : ℂ) :
    inducedMultiplicity (V := M.part (shifted I a)) (intoStar I) eta
        (M.summand (shifted I a)) =
    inducedMultiplicity (V := M.part a) (intoEven I) eta (M.summand a) := by
  rw [inducedMultiplicity_eq,inducedMultiplicity_eq]
  exact (M.transport a).finrank_eq.symm

end Metric

end BMSZ.Counting.Paired
