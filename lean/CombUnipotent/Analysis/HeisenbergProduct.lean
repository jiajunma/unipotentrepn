import CombUnipotent.Analysis.HeisenbergChart

/-! # Failure of the printed estimate in Lemma 6.8 on actual oscillator vectors -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Oscillator
open Real RankOne

theorem diagonal_power (v : Coord 1) :
    psi 2 v ^ 4 * psi 2 v ^ 4 = oldPower 4 (v 0) ^ 4 := by
  have he : psi 2 v = (cosh (v 0 / 2) ^ 2)⁻¹ := by
    rw [psi,Fin.prod_univ_one,Real.rpow_neg (cosh_pos _).le]
    simp
  rw [he,oldPower]
  ring

variable {G H K : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  {W : Oscillator (G × H) 8} {T : G → Coord 1} {U : H → Coord 1}

/-- Two balanced quaternionic planes have defining complex dimension four
on either side. The same test vectors work against every pair of
seminorms, with no assumption on their continuity or compact characters. -/
theorem product_fails
    (D : CartanFrames K W 2 0 0 (T ∘ Prod.fst) (U ∘ Prod.snd))
    (hT : ∀ a : ℝ, 0 ≤ a → ∃ g, T g 0 = a)
    (hU : ∀ a : ℝ, 0 ≤ a → ∃ h, U h 0 = a) :
    ¬ ∃ p q : Seminorm ℂ (Model 8), ∀ g h u v,
      ‖W.coeff (g,h) u v‖ ≤ psi 2 (T g) ^ 4 * psi 2 (U h) ^ 4 * p u * q v := by
  rintro ⟨p,q,h⟩
  let u := Vacuum.vector 8
  let C := p u * q u
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨a,ha,hs⟩ := no_product (C+1) (by positivity)
  obtain ⟨g,hg⟩ := hT a ha
  obtain ⟨y,hy⟩ := hU a ha
  have hu : U y = T g := by
    funext i
    rw [Subsingleton.elim i 0,hg,hy]
  obtain ⟨ζ,hζ,he⟩ := D.value (g,y)
  have he' := he.rank_one_abs hζ
  simp only [Function.comp_apply,hg,hy] at he'
  have hw := h g y u u
  change ‖W.vacuum (g,y)‖ ≤ _ at hw
  rw [he',hu,diagonal_power,hg,mul_assoc _ (p u)] at hw
  have hi : 0 < oldPower 4 a := by unfold oldPower; positivity
  have hpow : C ≤ (C + 1)^4 := by
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by linarith) (by decide))
  have hx := pow_lt_pow_left₀ hs (mul_nonneg (by positivity) hi.le) (by decide : (4:ℕ) ≠ 0)
  rw [mul_pow,mul_comm] at hx
  exact (not_lt.mpr (hw.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))) hx

end BMSZ.Analysis.Heisenberg.Oscillator
