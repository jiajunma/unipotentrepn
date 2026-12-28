import CombUnipotent.Theory.GoodOscillatorFrame

/-! # Uniform quadratic loss of the vacuum overlap -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Real
variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}
    {D : Adapted C l} (P : Line D)

theorem overlap {x u : ℝ} (hx : 0 ≤ x) (hu : exp x - 1 ≤ u) :
    log (cosh x) ≤ u ^ 2 := by
  have he := one_le_exp_iff.mpr hx
  have h : 2 * exp x * (cosh x - 1) = (exp x - 1)^2 := by
    rw [cosh_eq,exp_neg]
    field_simp
    ring
  have h₀ : 0 ≤ cosh x - 1 :=
    nonneg_of_mul_nonneg_right (h.symm ▸ sq_nonneg _) (by positivity)
  exact (log_le_sub_one_of_pos (cosh_pos x)).trans
    ((le_mul_of_one_le_left h₀ (by linarith : 1 ≤ 2 * exp x)).trans
      (h.trans_le (pow_le_pow_left₀ (sub_nonneg.mpr he) hu 2)))

theorem modulus (hd : ∀ t, Diagonal (P.move t)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[≠] 0, 1 - ‖P.scalar t‖ ^ 2 ≤ (|t| * M)^2 := by
  obtain ⟨M,hM,hm⟩ := P.uniform
  refine ⟨√l * M,by positivity,?_⟩
  filter_upwards [hm] with t ht
  obtain ⟨w,hw,e,j,k,h⟩ := hd t
  have hs : ∑ i, log (cosh (w i)) ≤ l * (|t| * M)^2 := by
    have he := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ overlap (hw i) (stretch P ht h i))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using he
  rw [Line.scalar,e]
  simp only [RankOne.overlap_eq,← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib]
  rw [pow_two (exp _),← Real.exp_add,mul_pow,mul_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
  nlinarith [Real.add_one_le_exp (-(∑ i, log (cosh (w i)))/2 + -(∑ i, log (cosh (w i)))/2)]

end BMSZ.Theory.GoodOscillator
