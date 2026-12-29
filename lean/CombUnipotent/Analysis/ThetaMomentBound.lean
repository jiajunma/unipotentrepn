import CombUnipotent.Analysis.ThetaBand

/-! # A uniform bound independent of the dimension of the compact type -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap
open scoped Classical

theorem absorb_moment {m D c : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hc : 0 ≤ c) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, 0 ≤ x →
      (∀ s : ℝ, 0 < s → m*x ≤ D * ((c + s*s*x)/(2*s))) → x ≤ R := by
  let s := m/(D+1)
  have hs : 0 < s := div_pos hm (by linarith)
  have he : D*s ≤ m := by
    have h : (D+1)*s = m := mul_div_cancel₀ m (by linarith : D + 1 ≠ 0)
    linarith
  refine ⟨D*c/(m*s), by positivity, fun x hx h ↦ (le_div_iff₀ (by positivity)).mpr ?_⟩
  have h₁ := h s hs
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2*s)] at h₁
  have h₂ := mul_le_mul_of_nonneg_right he (mul_nonneg hs.le hx)
  linarith

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (a : I → Module.End ℂ V)

/-- A compact type with high Casimir eigenvalue must acquire a substantially
lower eigenvalue after tensoring with the dual defining module. -/
theorem uniform_compact_bound {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (ht : ∀ i, trace ℂ V (a i) = 0)
    (ha : ∀ i j, trace ℂ V (a i * a j) = if i = j then -(m:ℂ) else 0)
    (hc : ∀ i, Commute (laplace a) (a i)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ W] [Nontrivial W] (b : I → Module.End ℂ W) (z : ℂ),
      0 ≤ z.re → laplace b = z • LinearMap.id →
      (∀ t : ℝ, ∀ u : ℂ, (laplace (fun i ↦ diagonal (a i) ((t:ℂ) • b i))).HasEigenvalue u →
        0 ≤ u.re) →
      (∀ u : ℂ, (laplace (fun i ↦ diagonal (a i) (b i))).HasEigenvalue u → z.re - r ≤ u.re) →
      z.re ≤ R := by
  obtain ⟨c,hc₀,hmax⟩ := spectral_bound (laplace a)
  obtain ⟨R,hR,h⟩ := absorb_moment hm
    (show 0 ≤ (finrank ℂ V:ℝ) * ((r+c)/2) by positivity) hc₀
  refine ⟨R,hR,?_⟩
  intro W _ _ _ _ b z hz hb hpos hlow
  refine h z.re hz fun s hs ↦ ?_
  have h₁ := trace_square_upper ((r+c)/2) ((c + s*s*z.re)/(2*s)) (trace_mixed a b ht)
    (fun _ hv ↦ mixed_band hb hc hmax hlow hpos hv hs)
  rw [mixed_second_moment a b m ha z hb, Module.finrank_linearMap, Nat.cast_mul] at h₁
  have hw : (0:ℝ) < finrank ℂ W := by exact_mod_cast Module.finrank_pos
  apply (mul_le_mul_iff_right₀ hw).mp
  linarith

end BMSZ.Analysis.SectionTen.HarishChandra
