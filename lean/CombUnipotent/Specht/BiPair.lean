import CombUnipotent.Specht.BiSupport

/-! # Inner products of the representations attached to bipartitions -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm OAI.Saxl
variable {I J K G : Type} [Fintype I] [Fintype J] [Fintype K]
  {V W V' W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
  (e : I ⊕ J ≃ K)

theorem mean_const [Finite G] [Nonempty G] (c : ℂ) : mean (fun _ : G ↦ c) = c := by
  let := Fintype.ofFinite G
  rw [mean_eq,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

theorem inflate_mean (f : Perm I → ℂ) : mean (fun g : SignedPerm I ↦ f g.π) = mean f := by
  have he : mean (fun g : SignedPerm I ↦ f g.π) =
      mean (fun x : Perm I × (I → Bool) ↦ f x.1) :=
    mean_equiv (signsEquiv I) (fun _ ↦ rfl)
  rw [he,mean_prod]
  simp only [mean_const]

theorem promote_hom (ρ : Representation ℂ (Perm I × Perm J) V)
    (σ : Representation ℂ (Perm I × Perm J) W) :
    finrank ℂ ((promote ρ).IntertwiningMap (promote σ)) =
    finrank ℂ (ρ.IntertwiningMap σ) := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_hom,mean_hom,mean_prod,mean_prod (G := Perm I)]
  simp only [promote_char,Prod.snd_inv,Prod.fst_inv,inv_perm,parity_inv]
  simp_rw [mul_mul_mul_comm (parity _) _ (parity _),parity_sq,one_mul]
  exact (inflate_mean (fun p ↦ mean (fun y : SignedPerm J ↦
    σ.character (p,y.π) * ρ.character (p⁻¹,y.π⁻¹)))).trans
    (congrArg mean (funext fun p ↦ inflate_mean (fun q ↦
      σ.character (p,q) * ρ.character (p⁻¹,q⁻¹))))

theorem same_weight (ρ : Representation ℂ (Perm I × Perm J) V)
    (σ : Representation ℂ (Perm I × Perm J) W) :
    finrank ℂ ((bi e ρ).IntertwiningMap (bi e σ)) =
    finrank ℂ (ρ.IntertwiningMap σ) := by
  let m : Colors K (Fintype.card J) := ⟨coloring e,weight_coloring e⟩
  apply Nat.cast_injective (R := ℂ)
  rw [bi_cross,sum_eq_single m]
  · rw [← promote_hom,mean_hom,cross]
    refine congrArg mean (funext fun x ↦ ?_)
    rw [at_standard e σ m rfl,promote_char σ]
  · intro k _ hk
    exact cross_zero _ _ _ _ _ (fun he ↦ hk (Subtype.ext he))
  · simp

theorem bi_outer (ρ : Representation ℂ (Perm I) V) (σ : Representation ℂ (Perm J) W)
    (ρ' : Representation ℂ (Perm I) V') (σ' : Representation ℂ (Perm J) W') :
    finrank ℂ ((bi e (outer ρ σ)).IntertwiningMap (bi e (outer ρ' σ'))) =
    finrank ℂ (ρ.IntertwiningMap ρ') * finrank ℂ (σ.IntertwiningMap σ') := by
  rw [same_weight,outer_hom]

end BMSZ.Counting.Wreath
