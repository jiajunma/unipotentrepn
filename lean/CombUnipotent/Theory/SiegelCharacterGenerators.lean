import CombUnipotent.Theory.SiegelCharacterAxis

/-! # A fourth-order character is determined by one reflection -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Matrix

variable {ι : Type} [DecidableEq ι] [Fintype ι]

private theorem real_fourth (x : ℝˣ) (h : 0 < (x : ℝ)) : ∃ y : ℝˣ, y ^ 4 = x := by
  refine ⟨Units.mk0 (Real.sqrt (Real.sqrt x)) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)).ne',?_⟩
  apply Units.ext
  change (Real.sqrt (Real.sqrt x)) ^ 4 = (x : ℝ)
  rw [show 4 = 2 * 2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt h.le]

theorem positive_axis (χ : GL ι ℝ →* ℂ) (h : ∀ g, χ g ^ 4 = 1) (i : ι)
    (x : ℝˣ) (hx : 0 < (x : ℝ)) : χ (axis i x) = 1 := by
  obtain ⟨y,rfl⟩ := real_fourth x hx
  rw [map_pow,map_pow,h]

private theorem transvection_power (t : TransvectionStruct ι ℝ) :
    ∃ u : GL ι ℝ, (u ^ 4).val = t.toMatrix := by
  let u := GeneralLinearGroup.mkOfDetNeZero (transvection t.i t.j (t.c/4))
    (by rw [det_transvection_of_ne _ _ t.hij]; exact one_ne_zero)
  refine ⟨u,?_⟩
  rw [show 4 = 2 * 2 from rfl,pow_mul,sq,sq]
  change (transvection t.i t.j (t.c/4) * transvection t.i t.j (t.c/4)) *
    (transvection t.i t.j (t.c/4) * transvection t.i t.j (t.c/4)) =
      transvection t.i t.j t.c
  rw [transvection_mul_transvection_same _ _ t.hij,
    transvection_mul_transvection_same _ _ t.hij]
  congr 1
  ring

theorem axis_ext {χ ψ : GL ι ℝ →* ℂ} (hc : ∀ g, χ g ^ 4 = 1) (hp : ∀ g, ψ g ^ 4 = 1)
    (h : ∀ i, χ (axis i (-1)) = ψ (axis i (-1))) : χ = ψ := by
  have hd (i : ι) (x : ℝˣ) : χ (axis i x) = ψ (axis i x) := by
    rcases lt_or_gt_of_ne x.ne_zero with hn | hn
    · have h₀ : 0 < ((-x : ℝˣ) : ℝ) := neg_pos.mpr hn
      rw [show x = (-1 : ℝˣ) * -x by simp,map_mul,map_mul,map_mul,h,
        positive_axis _ hc _ _ h₀,positive_axis _ hp _ _ h₀]
    · rw [positive_axis _ hc _ _ hn,positive_axis _ hp _ _ hn]
  have ha : χ.comp GeneralLinearGroup.diagonal = ψ.comp GeneralLinearGroup.diagonal := by
    apply MonoidHom.ext
    intro z
    rw [← Finset.univ_prod_mulSingle z,map_prod,map_prod]
    exact Finset.prod_congr rfl (fun i _ ↦ hd i _)
  apply MonoidHom.ext
  intro g
  let P (A : Matrix ι ι ℝ) := ∃ u : GL ι ℝ, u.val = A ∧ χ u = ψ u
  suffices P g.val by
    obtain ⟨u,hu,he⟩ := this
    rwa [← (Units.ext hu : u = g)]
  apply diagonal_transvection_induction_of_det_ne_zero P g.val (GeneralLinearGroup.det_ne_zero g)
  · intro d ht
    rw [det_diagonal] at ht
    let c := fun i ↦ Units.mk0 (d i) (Finset.prod_ne_zero_iff.mp ht i (Finset.mem_univ _))
    exact ⟨GeneralLinearGroup.diagonal c,rfl,DFunLike.congr_fun ha c⟩
  · intro t
    obtain ⟨u,hu⟩ := transvection_power t
    exact ⟨u ^ 4,hu,by rw [map_pow,map_pow,hc,hp]⟩
  · rintro _ _ _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
    exact ⟨u*v,rfl,by rw [map_mul,map_mul,hu,hv]⟩


/-- No continuity hypothesis on the character is needed. -/
theorem real_cases {χ : GL ι ℝ →* ℂ} (h : ∀ g, χ g ^ 4 = 1) :
    χ = 1 ∨ χ = GLUnitary.signDet ι := by
  by_cases ht : ∀ i, χ (axis i (-1)) = 1
  · exact .inl (axis_ext h (fun _ ↦ one_pow _) ht)
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  have hq : χ (axis i (-1)) = -1 := by
    apply (sq_eq_one_iff.mp ?_).resolve_left hi
    rw [← map_pow,← map_pow,neg_sq,one_pow,map_one,map_one]
  right
  apply axis_ext h
  · intro g
    rcases GLUnitary.signDet_cases g with he | he <;> rw [he] <;> norm_num
  · intro j
    rw [axis_equal χ j i,hq,sign_axis]

end BMSZ.Theory.SiegelCharacter
