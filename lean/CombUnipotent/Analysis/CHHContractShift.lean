import CombUnipotent.Analysis.CHHContractBound

/-! # The real shifted form associated with a Hermitian test -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH.Contract
open MeasureTheory Filter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {f a w : Fin r → G → ℂ}

def sub (t : ℝ) (f a : Fin r → G → ℂ) : Fin r → G → ℂ :=
  fun i x ↦ (t : ℂ) * f i x - a i x

omit [Group G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem good_sub (t : ℝ) (hf : Good f) (ha : Good a) : Good (sub t f a) := by
  intro i
  exact ⟨(continuous_const.mul (hf i).1).sub (ha i).1,
    ((hf i).2.smul_left (f := fun _ ↦ (t : ℂ))).sub (ha i).2⟩

theorem reg_sub (t : ℝ) (hf : Good f) (ha : Good a) (hw : Good w)
    (i j : Fin r) (g : G) :
    regCoeff dg (sub t f a i) (w j) g = (t : ℂ) * regCoeff dg (f i) (w j) g -
      regCoeff dg (a i) (w j) g := by
  have hi {u : Fin r → G → ℂ} (hu : Good u) :
      Integrable (fun x ↦ star (u i x) * w j (g⁻¹ * x)) dg := by
    apply ((hu i).1.star.mul ((hw j).1.comp
      (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (show IsCompact (tsupport (u i)) from (hu i).2)
    intro x hx
    have hz : u i x = 0 := not_ne_iff.mp fun h ↦ hx (subset_tsupport _ h)
    simp [hz]
  rw [regCoeff,regCoeff,regCoeff,← integral_const_mul,
    ← integral_sub ((hi hf).const_mul (t : ℂ)) (hi ha)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [sub,star_sub,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

omit [CompactSpace D] in
theorem regular_sub (t : ℝ) (hf : Good f) (ha : Good a) (hw : Good w) :
    regular D dg (good_sub t hf ha) hw =
      (t : ℂ) • regular D dg hf hw - regular D dg ha hw := by
  ext i j g
  exact reg_sub dg t hf ha hw i j g

def shift (L : DualTest D r) (t : ℝ) (hf : Good f) (ha : Good a) : ℝ :=
  (L (regular D dg hf ha) + (t : ℂ) * (∑ i, regCoeff dg (f i) (a i) 1)).re

theorem shift_sub (L : DualTest D r) (t : ℝ) (hf : Good f) (ha : Good a) (hw : Good w) :
    shift dg L t (good_sub t hf ha) hw = t * shift dg L t hf hw - shift dg L t ha hw := by
  unfold shift
  rw [regular_sub dg t hf ha hw,map_sub,map_smul]
  simp only [reg_sub dg t hf ha hw,Finset.sum_sub_distrib,← Finset.mul_sum,smul_eq_mul,
    Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,mul_sub]
  ring

theorem shift_diag (L : DualTest D r) (t : ℝ) (hf : Good f) :
    shift dg L t hf hf = (L (regular D dg hf hf)).re + t * (∑ i, energy dg (f i)) := by
  unfold shift
  simp only [Complex.add_re,Complex.re_ofReal_mul,← energy_eq_regCoeff,
    ← Complex.ofReal_sum,Complex.ofReal_re]

theorem shift_symm (L : DualTest D r) (hs : Hermitian L) (t : ℝ) (hf : Good f) (ha : Good a) :
    shift dg L t hf ha = shift dg L t ha hf := by
  have he : L (regular D dg hf ha) = star (L (regular D dg ha hf)) := by
    apply hs
    intro i j g h hgh
    change regCoeff dg (f i) (a j) g = star (regCoeff dg (a j) (f i) h)
    rw [← hgh,reg_star dg]
  have hh : (∑ i, regCoeff dg (f i) (a i) 1) =
      star (∑ i, regCoeff dg (a i) (f i) 1) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [reg_star dg,inv_one]
  unfold shift
  rw [he,hh]
  simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.star_def,Complex.conj_re]

end BMSZ.Analysis.Positive.CHH.Contract
