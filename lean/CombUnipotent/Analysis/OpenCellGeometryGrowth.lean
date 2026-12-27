import CombUnipotent.Analysis.OpenCellGeometryQuotient

/-! # Moderate growth measured on the Cartan subgroup -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Real

variable {G V E K : Type*} [MeasurableSpace G] {dg : Measure G}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  {n : ℕ} {J : Coord n → ℝ} {T : Cartan dg J}
  {A : G → V →L[ℝ] V} {ρ : G → E →L[ℂ] E}

theorem Expands.moderate (h : Expands T A)
    (hg : ∀ p : Seminorm ℂ E, Continuous p → ∃ (c : ℝ) (q : Seminorm ℂ E), Continuous q ∧
      ∀ g x, p (ρ g x) ≤ q x * exp (c * mass (T.coord g))) : Moderate A ρ := by
  intro p hp
  obtain ⟨c,q,hq,hg⟩ := hg p hp
  obtain ⟨k,hk⟩ := exists_nat_gt c
  refine ⟨n*k,q,hq,fun g x ↦ (hg g x).trans
    (mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _))⟩
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk.le (mass_nonneg (T.coord g)))).trans ?_
  rw [exp_natCast_mul,pow_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (h.mass_le g) _

variable [TopologicalSpace K] [CompactSpace K] [Group G]

/-- Compact factors are removed using joint continuity only on K times E. -/
theorem Expands.moderate_of_diagonal (h : Expands T A)
    (mul : ∀ g f x, ρ (g*f) x = ρ g (ρ f x))
    (k : K → G) (d : Coord n → G)
    (hk : Continuous (fun z : E × K ↦ ρ (k z.2) z.1))
    (hdec : ∀ g, ∃ u v, g = k u * d (T.coord g) * k v)
    (hd : ∀ p : Seminorm ℂ E, Continuous p → ∃ (c : ℝ) (q : Seminorm ℂ E), Continuous q ∧
      ∀ t x, p (ρ (d t) x) ≤ q x * exp (c * mass t)) : Moderate A ρ := by
  apply h.moderate
  intro p hp
  obtain ⟨p',hp',hle⟩ := compact_family (fun y ↦ ρ (k y)) hk hp
  obtain ⟨c,r,hr,hg⟩ := hd p' hp'
  obtain ⟨q,hq,hb⟩ := compact_family (fun y ↦ ρ (k y)) hk hr
  refine ⟨c,q,hq,fun g x ↦ ?_⟩
  obtain ⟨u,v,he⟩ := hdec g
  conv_lhs => rw [he,mul,mul]
  exact (hle u _).trans ((hg _ _).trans (mul_le_mul_of_nonneg_right (hb v x) (exp_pos _).le))

end BMSZ.Analysis.OpenCell.Induction
