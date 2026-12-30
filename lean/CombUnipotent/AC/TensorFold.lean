import CombUnipotent.AC.TensorInsert

/-! # Eliminate the source quotient on representatives -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra
open scoped Classical TensorProduct
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {W : Type} [Ring W] [Algebra ℂ W]
  {L : Type} [LieRing L] [LieAlgebra ℂ L] {B : Type} [Ring B] [Algebra ℂ B]
  (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] W)
  (π : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] B)
  (J : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ L))
  (ker : ∀ u, u ∈ J ↔ π u = 0) (onto : Function.Surjective π)

def retractLinear (onto : Function.Surjective π) : B →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ L :=
  (π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)).choose

theorem split_eq (b : B) : π (retractLinear π onto b) = b :=
  DFunLike.congr_fun (π.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)).choose_spec b

/-- The section need not preserve the filtration. The formula below
makes the result independent of the section on every pure tensor. -/
def fold (onto : Function.Surjective π) : W ⊗[ℂ] B →ₗ[ℂ] RightSpace (incoming ρ J) :=
  (project (incoming ρ J)).comp <| TensorProduct.lift <|
    (LinearMap.mul ℂ W).flip.compl₂ (ρ.toLinearMap.comp ((antipode L).comp (retractLinear π onto)))

theorem fold_apply (w : W) (b : B) : fold ρ π J onto (w ⊗ₜ[ℂ] b) =
    project (incoming ρ J) (ρ (antipode L (retractLinear π onto b))*w) := rfl

include ker in
theorem fold_pure (w : W) (u : UniversalEnvelopingAlgebra ℂ L) :
    fold ρ π J onto (w ⊗ₜ[ℂ] π u) =
      project (incoming ρ J) (ρ (antipode L u)*w) := by
  rw [fold_apply,← sub_eq_zero,← map_sub,project_zero,← sub_mul,← map_sub,← map_sub]
  apply incoming_mul
  apply incoming_mem
  rw [ker,map_sub,split_eq,sub_self]

include ker in
theorem fold_diagonal (z : L) (x : W ⊗[ℂ] B) :
    fold ρ π J onto (diagonalLetter ρ π z * x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [mul_zero,map_zero]
  | add x y hx hy => rw [mul_add,map_add,hx,hy,zero_add]
  | tmul w b =>
    obtain ⟨u,rfl⟩ := onto b
    rw [diagonal_product,map_add,← map_mul,fold_pure ρ π J ker,fold_pure ρ π J ker,
      antipode_mul,antipode_letter,map_mul ρ,map_neg ρ,mul_neg,neg_mul,mul_assoc,
      map_neg,add_neg_cancel]

include ker in
theorem fold_kills (x : W ⊗[ℂ] B) (hx : x ∈ diagonalIdeal ρ π) :
    fold ρ π J onto x = 0 := by
  have h := right_zero (Algebra.lsmul ℂ ℂ (W ⊗[ℂ] B)) (fold ρ π J onto)
    (Set.range (diagonalLetter ρ π)) (by
      rintro _ ⟨z,rfl⟩ y
      exact fold_diagonal ρ π J ker onto z y) hx 1
  change fold ρ π J onto (x*1) = 0 at h
  rwa [mul_one] at h

def eliminate (ker : ∀ u, u ∈ J ↔ π u = 0) (onto : Function.Surjective π) :
    TensorSpace ρ π →ₗ[ℂ] RightSpace (incoming ρ J) :=
  ((diagonalIdeal ρ π).restrictScalars ℂ).liftQ (fold ρ π J onto)
    fun x hx ↦ fold_kills ρ π J ker onto x hx

theorem eliminate_pure (w : W) (u : UniversalEnvelopingAlgebra ℂ L) :
    eliminate ρ π J ker onto (tensorClass ρ π w (π u)) =
      project (incoming ρ J) (ρ (antipode L u)*w) :=
  fold_pure ρ π J ker onto w u

end BMSZ.AC.IdealTransfer
