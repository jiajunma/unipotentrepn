import CombUnipotent.Annihilator.SignedReflection

/-! # Weyl transport of vanishing coroots
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Transport a vanishing positive root, remembering its sign. -/
theorem vanishing_image (w : R.weyl) (z : B.Weight) (a : R.positive)
    (ha : z (R.coroot a.val) = 0) :
    ∃ b : R.positive, w.val z (R.coroot b.val) = 0 ∧
      (w.val a.val = b.val ∨ w.val a.val = -b.val) := by
  let p := fun u : B.Weight ≃ₗ[ℂ] B.Weight ↦
    ∀ (x : B.Weight) (b : R.positive), x (R.coroot b.val) = 0 →
      ∃ c : R.positive, u x (R.coroot c.val) = 0 ∧ (u b.val = c.val ∨ u b.val = -c.val)
  have base (r : R.positive) : p (R.reflect r) := by
    intro x b hb
    obtain ⟨c, d, hd, he, h⟩ := R.signed_reflection r b
    have k := h (R.reflect r x)
    rw [show R.reflect r (R.reflect r x) = x from (R.reflect r).symm_apply_apply x, hb] at k
    have hn : (d : ℂ) ≠ 0 := by
      exact_mod_cast (show d ≠ 0 from fun e ↦ by simp [e] at hd)
    refine ⟨c, (mul_eq_zero.mp k.symm).resolve_left hn, ?_⟩
    rcases mul_eq_zero.mp (show (d - 1) * (d + 1) = 0 by nlinarith) with h1 | h1
    · left
      simpa [sub_eq_zero.mp h1] using he
    · right
      simpa [eq_neg_of_add_eq_zero_left h1] using he
  have one : p 1 := fun x b hb ↦ ⟨b, hb, Or.inl rfl⟩
  have mul (u v : B.Weight ≃ₗ[ℂ] B.Weight) (hu : p u) (hv : p v) : p (u*v) := by
    intro x b hb
    obtain ⟨c, hc, he⟩ := hv x b hb
    obtain ⟨d, hd, hf⟩ := hu (v x) c hc
    refine ⟨d, hd, ?_⟩
    change u (v b.val) = _ ∨ u (v b.val) = _
    rcases he with he | he
    · rwa [he]
    rw [he, map_neg]
    exact hf.elim (fun e ↦ Or.inr (congrArg Neg.neg e))
      (fun e ↦ Or.inl ((congrArg Neg.neg e).trans (neg_neg _)))
  have both : p w.val ∧ p w.val⁻¹ := by
    refine Subgroup.closure_induction (motive := fun u _ ↦ p u ∧ p u⁻¹)
      ?_ ⟨one, by rw [inv_one]; exact one⟩ ?_ ?_ w.prop
    · rintro _ ⟨r, rfl⟩
      exact ⟨base r, base r⟩
    · intro u v _ _ hu hv
      rw [mul_inv_rev]
      exact ⟨mul _ _ hu.1 hv.1, mul _ _ hv.2 hu.2⟩
    · intro u _ hu
      rw [inv_inv]
      exact hu.symm
  exact both.1 z a ha

end BMSZ.Counting.Continuation.AV.Flag.Roots
