import CombUnipotent.CountingProof.WeylComponents
import CombUnipotent.CountingProof.WeylReciprocity

/-! # Counting (8.16) and the choice of the type I constituent -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Perm I) V}
  {σ : Representation ℂ (Perm I) W}
open LinearMap Representation
variable [Fintype I]

def intoEven (I : Type) [Fintype I] : H I →* even (Doubled I) := Subgroup.inclusion H_le

theorem eta_full (ρ : Representation ℂ (Perm I) V) (σ : Representation ℂ (Perm I) W) :
    inducedMultiplicity (H I).subtype eta (action ρ σ) =
      Module.finrank ℂ (IntertwiningMap ρ σ) :=
  (inducedMultiplicity_eq _ _ _).trans (etaEquiv ρ σ).finrank_eq

theorem eta_equal [FiniteDimensional ℂ V] [ρ.IsIrreducible] :
    inducedMultiplicity (H I).subtype eta (action ρ ρ) = 1 :=
  (inducedMultiplicity_eq _ _ _).trans (eta_one (ρ := ρ))

theorem eta_unequal [ρ.IsIrreducible] [σ.IsIrreducible] [IsEmpty (Representation.Equiv ρ σ)] :
    inducedMultiplicity (H I).subtype eta (action ρ σ) = 0 := by
  rw [eta_full]
  exact Module.finrank_zero_of_subsingleton

namespace Metric

variable [FiniteDimensional ℂ V] (M : Metric ρ)

/-- Restrict the action to one eigenspace, with the specified vector type. -/
def summand (a : ℂ) : @Representation ℂ (even (Doubled I)) (M.part a) _
    (inferInstance : (Group (even (Doubled I)))).toMonoid
    (inferInstance : (AddCommGroup (M.part a))).toAddCommMonoid _ :=
  (M.restricted a).toRepresentation

theorem simple_summands [Nonempty I] [ρ.IsIrreducible] :
    IsIrreducible (k := ℂ) (G := even (Doubled I)) (V := M.part 1) (M.summand 1) ∧
    IsIrreducible (k := ℂ) (G := even (Doubled I)) (V := M.part (-1)) (M.summand (-1)) :=
  M.irreducible_pair

/-- The eta-line on a summand as a subspace of the full model. -/
def line (a : ℂ) : characterSpace (V := M.part a) eta ((M.summand a).comp (intoEven I)) ≃ₗ[ℂ]
    ↥(etaSpace ρ ρ ⊓ M.part a : Submodule ℂ (model ρ ρ)) where
  toFun F := ⟨F.val.val,fun g ↦ congrArg Subtype.val (F.prop g),F.val.prop⟩
  invFun F := ⟨⟨F.val,F.prop.2⟩,fun g ↦ Subtype.ext (F.prop.1 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem eq_8_16 [ρ.IsIrreducible] :
    inducedMultiplicity (V := M.part 1) (intoEven I) eta (M.summand 1) = 1 ∧
    inducedMultiplicity (V := M.part (-1)) (intoEven I) eta (M.summand (-1)) = 0 := by
  rw [inducedMultiplicity_eq,inducedMultiplicity_eq,(M.line 1).finrank_eq,
    (M.line (-1)).finrank_eq]
  exact M.multiplicity

/-- The odd element conjugates the two summands into each other. -/
def switch {g : SignedPerm (Doubled I)} (hg : parity g = -1) :
    M.part 1 ≃ₗ[ℂ] M.part (-1) where
  toFun F := ⟨_,M.part_odd F.prop hg⟩
  invFun F := ⟨action ρ ρ g⁻¹ F.val,by
    have h := M.part_odd F.prop ((parity_inv g).trans hg)
    rwa [neg_neg] at h⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv F := Subtype.ext (rep_cancel' (action ρ ρ) g F.val)
  right_inv F := Subtype.ext (rep_cancel (action ρ ρ) g F.val)

theorem switch_action {g : SignedPerm (Doubled I)} (hg : parity g = -1)
    (k u : even (Doubled I)) (he : u.val = g * k.val * g⁻¹) (F : M.part 1) :
    M.switch hg (M.summand 1 k F) = M.summand (-1) u (M.switch hg F) := by
  apply Subtype.ext
  change action ρ ρ g (action ρ ρ k.val F.val) = action ρ ρ u.val (action ρ ρ g F.val)
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,he,inv_mul_cancel_right]

theorem rank_zero [IsEmpty I] [ρ.IsIrreducible] :
    M.part 1 = ⊤ ∧ M.part (-1) = ⊥ := by
  have h (F : model ρ ρ) : F ∈ etaSpace ρ ρ := by
    intro g
    have he : g = 1 := by
      apply Subtype.ext
      exact SignedPerm.ext (Equiv.ext (fun x ↦ isEmptyElim x.1)) (funext fun x ↦ isEmptyElim x.1)
    rw [he,Subgroup.coe_one,map_one,map_one,one_smul]
    rfl
  refine ⟨eq_top_iff.mpr fun F _ ↦ M.part_pos (h F),eq_bot_iff.mpr fun F hf ↦ ?_⟩
  exact M.part_neg one_ne_zero (M.part_pos (h F)) hf

end Metric
end BMSZ.Counting.Paired
