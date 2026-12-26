import CombUnipotent.Specht.BiComplete

/-! # Permutation of the blocks and twisting by the coordinate-sign product -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Sum
variable {G H L : Type} [Group G] [Group H] [Group L] [Finite G] [Finite H] [Finite L]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem coind_transport (φ : H →* G) (ψ : L →* G)
    (ρ : Representation ℂ H V) (σ : Representation ℂ L W)
    (u : H ≃ L) (b : G) (χ : G →* ℂ)
    (hb : ∀ h, ψ (u h) * b = b * φ h)
    (hx : ∀ h, σ.character (u h) = χ (φ h) * ρ.character h) (g : G) :
    χ g * (coind φ ρ).character g = (coind ψ σ).character g := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  let := Fintype.ofFinite L
  rw [coind_char,coind_char,mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ ?_
  intro x
  rw [← mean_mul]
  refine mean_equiv u ?_
  intro h
  have he : ψ (u h) * (b*x) = b*x*g ↔ φ h * x = x*g := by
    rw [← mul_assoc,hb,mul_assoc,mul_assoc b x g,mul_right_inj]
  change _ = if ψ (u h) * (b*x) = b*x*g then σ.character (u h) else 0
  simp only [he,hx]
  split
  next hh =>
    have hg : φ h = x*g*x⁻¹ := (eq_mul_inv_iff_mul_eq).mpr hh
    rw [hg,map_mul,map_mul,mul_comm _ (χ g),mul_assoc (χ g) (χ x) (χ x⁻¹),← map_mul χ x,mul_inv_cancel,map_one,mul_one]
  · simp

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (e : I ⊕ J ≃ K)

omit [Fintype I] [Fintype J] [Fintype K] in
theorem change_frame (d : I ⊕ J ≃ K) (x) :
    block d x * permute (e.symm.trans d) = permute (e.symm.trans d) * block e x := by
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    obtain ⟨i|j,rfl⟩ := e.surjective k <;> simp

omit [Fintype I] [Fintype J] [Fintype K] in
theorem change_order (d : J ⊕ I ≃ K) (x : SignedPerm I × SignedPerm J) :
    block d x.swap * permute (e.symm.trans ((sumComm _ _).trans d)) =
      permute (e.symm.trans ((sumComm _ _).trans d)) * block e x := by
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    obtain ⟨i|j,rfl⟩ := e.surjective k <;> simp

theorem change_character (d : I ⊕ J ≃ K) (ρ : Representation ℂ (Perm I × Perm J) V) :
    (bi e ρ).character = (bi d ρ).character := by
  funext g
  simpa only [bi,MonoidHom.one_apply,one_mul] using
    coind_transport (block e) (block d) (promote ρ) (promote ρ) (Equiv.refl _)
      (permute (e.symm.trans d)) 1 (change_frame _ _) (fun h ↦ (one_mul _).symm) g

theorem parity_block (x : SignedPerm I × SignedPerm J) :
    parity (block e x) = parity x.1 * parity x.2 := by
  rw [parity_apply,← Equiv.prod_comp e,Fintype.prod_sum_type]
  simp only [block_sign_left,block_sign_right,parity_apply]

variable {a b : ℕ}

theorem switch_label (e : Fin a ⊕ Fin b ≃ K) (d : Fin b ⊕ Fin a ≃ K)
    (p : Nat.Partition a) (q : Nat.Partition b) :
    (twist parity (label e p q)).character = (label d q p).character := by
  funext g
  rw [char_twist]
  refine coind_transport (block e) (block d) (promote (pairYoung p q)) (promote (pairYoung q p))
    (prodComm _ _) (permute (e.symm.trans ((sumComm _ _).trans d))) parity (change_order _ _) ?_ g
  rintro ⟨x,y⟩
  simp only [prodComm_apply,parity_block,promote_char,pair_trace]
  rw [mul_assoc,← mul_assoc (parity y),parity_sq,one_mul,mul_comm
    ((young p).character _)]
  rfl

end BMSZ.Counting.Wreath
