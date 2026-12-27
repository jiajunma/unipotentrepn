import CombUnipotent.Analysis.IntegralThetaGraded
import CombUnipotent.Orbit.PolynomialRank

/-! # The implication in (8.7) needed for boundedness, by powers of the two moment maps -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {xs : DualPart}

/-- Rank inequalities for the specified orbit closure. -/
def Below (x : Module.End ℂ V) (xs : DualPart) : Prop :=
  ∀ i, powerRank x i ≤ (xs.drop i).sum

theorem power_comp (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V) (n : ℕ) :
    (a.comp b)^(n+1) = a.comp (((b.comp a)^n).comp b) := by
  induction n with
  | zero => rw [pow_one,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ' _ (n+1),ih,pow_succ' _ n]
    rfl

theorem transfer_rank [FiniteDimensional ℂ V] (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V) (n : ℕ) :
    powerRank (a.comp b) (n+1) ≤ powerRank (b.comp a) n := by
  rw [powerRank,power_comp]
  let f := (b.comp a)^n
  exact rank_through (f.rangeRestrict.comp b) (a.comp f.range.subtype)

theorem tail_drop (xs : DualPart) (d n : ℕ) :
    (DualPart.momentDescent xs d).drop (n+1) = xs.drop (n+2) := by
  rw [show n+1 = 1+n from Nat.add_comm _ _,← List.drop_drop,List.drop_one,
    DualPart.momentDescent,tail_addFirst,← List.drop_one,← List.drop_one,
    List.drop_drop,List.drop_drop]
  congr 1
  omega

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- For the non-naive regular case, the second-power estimate alone
forces the first-power estimate by monotonicity of the Jordan columns. -/
theorem Below.transfer (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hd : xs.sum = finrank ℂ W)
    (hx : Below (b.comp a) (DualPart.momentDescent xs (finrank ℂ V))) :
    Below (a.comp b) xs := by
  have hh (n : ℕ) : powerRank (a.comp b) (n+2) ≤ (xs.drop (n+2)).sum := by
    have hh := (transfer_rank a b (n+1)).trans (hx (n+1))
    rwa [tail_drop] at hh
  rintro (_|_|n)
  · simpa using hd.ge
  · rcases h with he | ⟨_,he⟩
    · rw [List.drop_one]
      exact (transfer_rank a b 0).trans (by rw [Orbit.rank_zero,he])
    have h₀ := rank_step (a.comp b) 0
    have h₁ := rank_step (a.comp b) 1
    have h₂ := column_antitone (a.comp b) (show 0 ≤ 1 by decide)
    have h₃ := drop_step xs 0
    have h₄ := drop_step xs 1
    rw [Orbit.rank_zero] at h₀
    rw [List.drop_zero] at h₃
    have h₅ := hh 0
    simp only [Nat.reduceAdd] at h₀ h₁ h₃ h₄ h₅ ⊢
    omega
  · exact hh n

end BMSZ.Analysis.SectionTen.Moment
