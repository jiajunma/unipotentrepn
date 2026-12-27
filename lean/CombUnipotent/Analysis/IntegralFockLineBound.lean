import CombUnipotent.Analysis.IntegralFockPhaseEstimate
import CombUnipotent.Analysis.SymplecticCompactAction

/-! # The exact Gaussian overlap and its quadratic estimate on noncompact paths -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open Filter Topology
variable [FiniteDimensional ℂ E] {D : Adapted C l}

namespace Line
variable (P : Line D)

private theorem modulus (R T : Implementer l) (hr : R.UnitaryFrame) (w : Coord l)
    (hs : ∀ a, R.sym (T.sym a) = Heisenberg.diagonal w (R.sym a)) :
    ‖Heisenberg.pairing (T.op (Vacuum.vector l)) (Vacuum.vector l)‖ =
      ∏ i, RankOne.overlap (w i) := by
  let U := (R.op.toContinuousLinearMap.comp T.op.toContinuousLinearMap).comp
    R.op.symm.toContinuousLinearMap
  have hi (u v : Model l) : Heisenberg.pairing (U u) (U v) = Heisenberg.pairing u v := by
    change Heisenberg.pairing (R.op (T.op (R.op.symm u))) (R.op (T.op (R.op.symm v))) = _
    rw [R.iso,T.iso,← R.iso (R.op.symm u) (R.op.symm v)]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hc (a : Point l) (u : Model l) : U (Heisenberg.rho a u) = Heisenberg.rho (Heisenberg.diagonal w a) (U u) := by
    obtain ⟨a,rfl⟩ := R.sym.surjective a
    obtain ⟨v,rfl⟩ := R.op.surjective u
    rw [← R.cov]
    simp only [U,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [T.cov,R.cov,hs]
  obtain ⟨ζ,hζ,h⟩ := diagonal_unique w U hi hc
  obtain ⟨β,hβ,hb⟩ := R.vacuum hr
  have he : R.op (T.op (Vacuum.vector l)) = ζ • scale w (R.op (Vacuum.vector l)) := by
    simpa only [U,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using h (R.op (Vacuum.vector l))
  rw [← R.iso,he,hb,map_smul,smul_comm ζ β]
  have hn (u v : Model l) : ‖Heisenberg.pairing (β • u) (β • v)‖ =
      ‖Heisenberg.pairing u v‖ := by
    simp only [pairing_wave,map_smul,inner_smul_left,inner_smul_right,norm_mul,
      Complex.norm_conj,hβ,one_mul]
  rw [hn,vacuum_coefficient,norm_mul,hζ,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply abs_of_nonneg
  exact prod_nonneg fun i _ ↦ by rw [RankOne.overlap_eq]; exact (exp_pos _).le

omit [FiniteDimensional ℂ E] in
theorem coordinates {P : Line D} (R : Reflection P) (t : ℝ) :
    ∃ w : Coord l, (∀ i, 0 ≤ w i) ∧ ‖P.scalar t‖ = ∏ i, RankOne.overlap (w i) ∧
      ∀ i, ∃ x : Phase l, x ≠ 0 ∧ D.act (P.phase t) x = exp (w i) • x := by
  have hn : 2*l = finrank ℝ (Phase l) := by
    simp [Phase,finrank_euclideanSpace,mul_comm]
  obtain ⟨w,U,hw,hu,hA⟩ := (R.polar t).diagonal hn
  let B := CompactFrame.rotations l
  obtain ⟨k,hk⟩ := B.onto U hu
  refine ⟨w,hw,modulus _ _ (B.unitary k) w ?_,?_⟩
  · intro a
    obtain ⟨x,z,rfl⟩ := point_surj a
    rw [P.cover,B.acts,B.acts,hk]
    exact point_scale (hA x) z
  intro i
  let y : Phase l := EuclideanSpace.single (i,true) 1
  refine ⟨U.symm y,?_,?_⟩
  · intro h
    have hy : y = 0 := by rw [← U.apply_symm_apply y,h,map_zero]
    have ht := congrArg (fun z : Phase l ↦ z (i,true)) hy
    simp [y] at ht
  apply U.injective
  ext j
  rw [hA,map_smul,U.apply_symm_apply]
  by_cases he : j = (i,true)
  · subst j; rfl
  simp [y,he]

private theorem log_bound (w : ℝ) (hw : 0 ≤ w) : log (cosh w) ≤ (exp w - 1)^2 := by
  have h₁ := log_le_sub_one_of_pos (cosh_pos w)
  have h₂ : 1 ≤ exp w := one_le_exp_iff.mpr hw
  suffices h : cosh w - 1 ≤ (exp w - 1)^2 by exact h₁.trans h
  have e : 2 * exp w * (cosh w - 1) = (exp w - 1)^2 := by
    rw [cosh_eq,exp_neg]
    field_simp
    ring
  have h₃ : 0 ≤ cosh w - 1 := nonneg_of_mul_nonneg_right (e.symm ▸ sq_nonneg _) (by positivity)
  nlinarith

omit [FiniteDimensional ℂ E] in
include P in
theorem modulus_bound (R : Reflection P) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ), 2*(1-‖P.scalar t‖) ≤ (t*M)^2 := by
  obtain ⟨M,hM,hm⟩ := P.uniform
  refine ⟨√l * M,?_⟩
  filter_upwards [hm] with t ht
  obtain ⟨w,hw,e,h⟩ := coordinates R t
  have he (i : Fin l) : log (cosh (w i)) ≤ (t*M)^2 := by
    obtain ⟨x,hx,h₁⟩ := h i
    have hb := ht x
    rw [h₁,show exp (w i) • x - x = (exp (w i) - 1) • x by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs] at hb
    have hi := le_of_mul_le_mul_right hb (norm_pos_iff.mpr hx)
    apply (log_bound _ (hw i)).trans
    rw [← sq_abs (exp _ - 1)]
    refine (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans ?_
    rw [mul_pow,sq_abs,mul_pow]
  have hs := Finset.sum_le_sum (s := univ) (fun i _ ↦ he i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [e]
  simp only [RankOne.overlap_eq,← Real.exp_sum,← sum_div,sum_neg_distrib]
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg l)]
  nlinarith [Real.add_one_le_exp (-(∑ i, log (cosh (w i)))/2)]

end Line
end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
