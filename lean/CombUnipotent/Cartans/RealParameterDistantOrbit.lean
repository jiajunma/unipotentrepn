import CombUnipotent.Cartans.RealParameterDistance

/-! # A regular integral displacement isolating the desired stabilizer orbit -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Filter
open scoped RealInnerProductSpace

variable {E L W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup L] [Finite W]

/-- If dx belongs to the lattice, then η may be taken to be ndx + β.
The point x + η is regular and a translate x + γ in its orbit with
‖γ‖ ≤ ‖η‖ can only be obtained by an element fixing x. -/
theorem distant (j : L →+ E) (w : W → E ≃ₗᵢ[ℝ] E)
    (faith : ∀ g, (∀ β, w g (j β) = j β) → ∀ x, w g x = x)
    (x : E) (y : L) (d : ℕ) (hd : 0 < d) (hy : j y = d • x) :
    ∃ η : L, (∀ g, w g (x + j η) = x + j η → ∀ z, w g z = z) ∧
      ∀ g, ‖w g (x + j η) - x‖ ≤ ‖j η‖ → w g x = x := by
  obtain ⟨β,hβ⟩ := avoid_fixed j w faith
  have hr : ∀ᶠ n : ℕ in atTop, ∀ g ∈ (Set.univ : Set W),
      w g x ≠ x → ‖j (n • y + β)‖ < ‖w g (x + j (n • y + β)) - x‖ := by
    apply (eventually_all_finite Set.finite_univ).mpr
    intro g _
    by_cases h : w g x = x
    · exact Eventually.of_forall fun _ hn ↦ (hn h).elim
    have he : (w g).symm x ≠ x := fun p ↦ h ((congrArg (w g) p.symm).trans
      ((w g).apply_symm_apply x))
    filter_upwards [far x (j β) _ ((w g).symm.norm_map x) he d hd] with n hn
    intro _
    rw [← (w g).symm.norm_map (w g _ - x),map_sub,(w g).symm_apply_apply]
    rw [map_add,map_nsmul,hy,← Nat.cast_smul_eq_nsmul ℝ d,← Nat.cast_smul_eq_nsmul ℝ n,
      smul_smul]
    exact hn
  obtain ⟨n,hn⟩ := hr.exists
  have hc : ∀ g, ‖w g (x + j (n • y + β)) - x‖ ≤ ‖j (n • y + β)‖ → w g x = x :=
    fun g h ↦ Classical.byContradiction fun e ↦ (hn g (Set.mem_univ _) e).not_ge h
  refine ⟨n • y + β,?_,hc⟩
  intro g h
  have hh := hc g (by rw [h,add_sub_cancel_left])
  apply hβ g
  simp only [map_add,map_nsmul,hy,hh] at h
  exact add_left_cancel (add_left_cancel h)

end BMSZ.Counting.Continuation.Wall
