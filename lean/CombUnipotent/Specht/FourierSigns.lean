import CombUnipotent.Specht.LinearTests

/-! # Fourier expansion along independent sign changes in Counting (8.16) -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm
variable {I : Type}

def signsEquiv (I : Type) : SignedPerm I ≃ Perm I × (I → Bool) where
  toFun g := (g.π,fun i ↦ decide (g.ε i ≠ 1))
  invFun x := ⟨x.1,fun i ↦ if x.2 i then -1 else 1,fun i ↦ by split <;> simp⟩
  left_inv g := by
    refine SignedPerm.ext ?_ ?_
    · rfl
    funext i
    change (if decide (g.ε i ≠ 1) then (-1:ℂ) else 1) = g.ε i
    rcases g.signs i with h|h <;> norm_num [h]
  right_inv := by
    rintro ⟨p,a⟩
    refine Prod.ext rfl (funext fun i ↦ ?_)
    change decide ((if a i then (-1:ℂ) else 1) ≠ 1) = a i
    cases a i <;> norm_num

theorem card_signed (I : Type) [Finite I] :
    Nat.card (SignedPerm I) = Nat.card (Perm I) * Nat.card (I → Bool) := by
  rw [Nat.card_congr (signsEquiv I),Nat.card_prod]

/-- A normalized finite sum independent of a choice of enumeration. -/
def mean {G : Type} [Finite G] (f : G → ℂ) : ℂ :=
  let := Fintype.ofFinite G
  (Nat.card G : ℂ)⁻¹ * ∑ g, f g

theorem mean_eq {G : Type} [Fintype G] (f : G → ℂ) :
    mean f = (Nat.card G : ℂ)⁻¹ * ∑ g, f g := by
  unfold mean
  rw [Subsingleton.elim (Fintype.ofFinite G) (inferInstance : Fintype G)]

theorem mean_equiv {G H : Type} [Finite G] [Finite H] (e : G ≃ H)
    {f : G → ℂ} {h : H → ℂ} (he : ∀ g, f g = h (e g)) : mean f = mean h := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  rw [mean_eq,mean_eq,Nat.card_congr e,Fintype.sum_equiv e f h he]

theorem mean_prod {G H : Type} [Finite G] [Finite H] (f : G × H → ℂ) :
    mean f = mean (fun g ↦ mean (fun h ↦ f (g,h))) := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  simp only [mean_eq,Nat.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type,
    ← mul_sum]
  ring

theorem mean_sum {G A : Type} [Finite G] [Fintype A] (f : A → G → ℂ) :
    mean (fun g ↦ ∑ a, f a g) = ∑ a, mean (f a) := by
  let := Fintype.ofFinite G
  simp only [mean_eq,← mul_sum]
  rw [sum_comm]

theorem mean_mul {G : Type} [Finite G] (a : ℂ) (f : G → ℂ) :
    mean (fun g ↦ a * f g) = a * mean f := by
  let := Fintype.ofFinite G
  rw [mean_eq,mean_eq,← mul_sum,mul_left_comm]

theorem mean_mult {G H V : Type} [Group G] [Group H] [Finite H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (φ : H →* G) (χ : H →* ℂ) :
    (inducedMultiplicity φ χ ρ : ℂ) = mean (fun h ↦ ρ.character (φ h) * χ h⁻¹) := by
  let := Fintype.ofFinite H
  rw [mult_avg,mean_eq,average]

variable [Fintype I]

/-- A subset of the letters specifies a character of the sign group. -/
def phase (m : I → Bool) (g : SignedPerm I) : ℂ :=
  ∏ i, if m i then g.ε i else 1

theorem phase_mul (m : I → Bool) (g h : SignedPerm I) :
    phase m (g*h) = phase (m ∘ h.π.symm) g * phase m h := by
  rw [phase,phase,phase,← Equiv.prod_comp h.π (fun i ↦ if (m ∘ h.π.symm) i then g.ε i else 1),
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [Function.comp_apply,Equiv.symm_apply_apply,mul_sign]
  split <;> simp

theorem phase_flip [DecidableEq I] (m : I → Bool) (i : I) :
    phase m (SignedPerm.flip i) = if m i then -1 else 1 := by
  unfold phase
  rw [prod_eq_single i]
  · simp [SignedPerm.flip]
  · intro j _ h
    simp [SignedPerm.flip,h]
  · simp

@[simp] theorem phase_permute (m : I → Bool) (p : Perm I) :
    phase m (permute p) = 1 := by simp [phase]

theorem phase_total [DecidableEq I] (g : SignedPerm I) :
    (∑ m : I → Bool, phase m g) =
      if g = permute g.π then (Nat.card (I → Bool) : ℂ) else 0 := by
  by_cases he : g = permute g.π
  · rw [ite_eq_left he]
    have hw (m : I → Bool) : phase m g = 1 := by rw [he,phase_permute]
    simp [hw,Nat.card_eq_fintype_card]
  rw [ite_eq_right he]
  have hn : ∃ i, g.ε i ≠ 1 := by
    by_contra! h
    exact he (SignedPerm.ext rfl (funext h))
  obtain ⟨i,hi⟩ := hn
  unfold phase
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) ↦ if b then g.ε i else 1)]
  exact prod_eq_zero (mem_univ i) (by simp [(g.signs i).resolve_left hi])

theorem fourier [DecidableEq I] (f : SignedPerm I → ℂ) :
    mean (fun p ↦ f (permute p)) =
      ∑ m : I → Bool, mean (fun g ↦ f g * phase m g) := by
  let := Fintype.ofFinite (SignedPerm I)
  rw [← mean_sum (fun m g ↦ f g * phase m g),mean_eq,mean_eq]
  simp only [← mul_sum,phase_total,mul_ite,mul_zero]
  have h : (∑ g : SignedPerm I,
      if g = permute g.π then f g * (Nat.card (I → Bool) : ℂ) else 0) =
      ∑ p : Perm I, f (permute p) * (Nat.card (I → Bool) : ℂ) := by
    rw [← sum_filter]
    refine sum_bij (fun g _ ↦ g.π) (by simp) ?_ ?_ ?_
    · intro g hg h hh e
      exact (mem_filter.mp hg).2.trans ((congrArg permute e).trans (mem_filter.mp hh).2.symm)
    · exact fun p _ ↦ ⟨permute p,by simp,rfl⟩
    · intro g hg
      rw [← (mem_filter.mp hg).2]
  rw [h,← sum_mul,card_signed,Nat.cast_mul,mul_inv_rev]
  have hn : (Nat.card (I → Bool) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  field_simp

end BMSZ.Counting.Wreath
