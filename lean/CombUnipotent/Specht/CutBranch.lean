import CombUnipotent.Specht.BlockAverage

/-! # Induction from the symmetric group to the signed group in (8.16) -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm OAI.Saxl
variable {a b n : ℕ} {G H V : Type} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def ordinary (col : Bool) : Perm (Fin n) →* ℂ := if col then signC else 1

/-- The four one-dimensional factors. The flag selects the permutation
sign and the side selects the product of coordinate signs. -/
def factor (col side : Bool) : SignedPerm (Fin n) →* ℂ :=
  ((ordinary col).comp project) * power side

def cutChar (col : Bool) (r : Fin (n+1)) :
    SignedPerm (Fin (n-r.val)) × SignedPerm (Fin r.val) →* ℂ :=
  pairChar (factor col false) (factor col true)

theorem ordinary_block (col : Bool) (e : Fin a ⊕ Fin b ≃ Fin n)
    (x : SignedPerm (Fin a) × SignedPerm (Fin b)) :
    ordinary col (block e x).π = ordinary col x.1.π * ordinary col x.2.π := by
  cases col
  · change (1:ℂ) = 1*1
    simp
  change signC (e.permCongr (Perm.sumCongr x.1.π x.2.π)) = signC _ * signC _
  rw [signC_def,Perm.sign_permCongr,Perm.sign_sumCongr,Units.val_mul,Int.cast_mul]
  rfl

theorem ordinary_inv (col : Bool) (g : Perm (Fin n)) :
    ordinary col g⁻¹ = ordinary col g := by
  cases col
  · rfl
  · exact signC_inv g

theorem parity_inv {I : Type} [Fintype I] (g : SignedPerm I) :
    parity g⁻¹ = parity g := by
  rw [← one_mul (parity g⁻¹),← parity_sq g, mul_assoc,← map_mul,mul_inv_cancel,
    map_one,mul_one]

theorem cutChar_inv (col : Bool) (r : Fin (n+1)) (x) :
    cutChar col r x⁻¹ = ordinary col (block (cuts r) x).π * parity x.2 := by
  change (ordinary col x.1.π⁻¹ * 1) * (ordinary col x.2.π⁻¹ * parity x.2⁻¹) = _
  rw [ordinary_inv,ordinary_inv,parity_inv,ordinary_block,mul_one,mul_assoc]

theorem ordinary_conj (col : Bool) (g h : SignedPerm (Fin n)) :
    ordinary col (h*g*h⁻¹).π = ordinary col g.π := by
  rw [mul_perm,mul_perm,inv_perm,map_mul,map_mul,mul_comm _ (ordinary col g.π),
    mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem direct_cut (col : Bool) (ρ : Representation ℂ (SignedPerm (Fin n)) V) :
    inducedMultiplicity permute (ordinary col) ρ =
    ∑ r : Fin (n+1), inducedMultiplicity (block (cuts r)) (cutChar col r) ρ := by
  let f := fun g : SignedPerm (Fin n) ↦ ρ.character g * ordinary col g.π
  have hf : Central f := fun g h ↦ by simp only [f,char_conj,ordinary_conj]
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum,mean_mult]
  simp only [mean_mult,ordinary_inv,cutChar_inv,← mul_assoc]
  exact permute_mean hf


theorem pair_apply {A B : Type} [Group A] [Group B] (ι : A →* B) (g : G) (a : A) :
    ((MonoidHom.id G).prodMap ι) (g,a) = (g,ι a) := rfl


theorem cut_branch [Finite G] (col : Bool) (φ : G × SignedPerm (Fin n) →* H) (χ : G →* ℂ)
    (ρ : Representation ℂ H V) :
    inducedMultiplicity (φ.comp ((MonoidHom.id G).prodMap permute))
      (pairChar χ (ordinary col)) ρ =
    ∑ r : Fin (n+1), inducedMultiplicity
      (φ.comp ((MonoidHom.id G).prodMap (block (cuts r)))) (pairChar χ (cutChar col r)) ρ := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum,mean_mult,mean_prod]
  simp_rw [mean_mult,mean_prod (G := G)]
  rw [← mean_sum]
  refine congrArg mean (funext fun a ↦ ?_)
  let f := fun g : SignedPerm (Fin n) ↦
    ρ.character (φ (a,g)) * (χ a⁻¹ * ordinary col g.π)
  have hf : Central f := by
    intro g h
    have he : (a,h*g*h⁻¹) = (1,h) * (a,g) * (1,h)⁻¹ := by simp
    simp only [f,ordinary_conj]
    rw [he,map_mul,map_mul,map_inv,char_conj]
  simp only [pairChar,MonoidHom.mul_apply,MonoidHom.comp_apply,MonoidHom.fst_apply,
    MonoidHom.snd_apply,Prod.fst_inv,Prod.snd_inv,pair_apply,
    ordinary_inv,cutChar_inv,← mul_assoc]
  simpa only [f,permute_perm,← mul_assoc] using permute_mean hf

end BMSZ.Counting.Wreath
