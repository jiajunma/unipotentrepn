import CombUnipotent.Analysis.RegularPlaneWeak
import CombUnipotent.Analysis.ActualExtensionPlane

/-! # Ball volumes on the split plane from the Cartan integration formula -/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open RootDensity MeasureTheory ActualExtension
open scoped ENNReal

variable {G : Type*} [MeasurableSpace G] {dg : Measure G} {n : ℕ}
  {J : Coord n → ℝ}

theorem ball (T : Cartan dg J) (R : ℝ)
    (hm : MeasurableSet {x | mass (T.coord x) ≤ R}) :
    dg {x | mass (T.coord x) ≤ R} =
      ∫⁻ t in {t | mass t ≤ R}, ENNReal.ofReal (J t) := by
  let B := {t : Coord n | mass t ≤ R}
  let K := {x | mass (T.coord x) ≤ R}
  have hb : MeasurableSet B := (isClosed_le
    (show Continuous (mass : Coord n → ℝ) by unfold mass; fun_prop) continuous_const).measurableSet
  let f := B.indicator (fun _ ↦ (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hb
  have hp (t) : 0 ≤ f t := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have he := T.formula f hf hp
  have h₁ : (fun g ↦ ENNReal.ofReal (f (T.coord g))) = K.indicator (fun _ ↦ 1) := by
    funext g
    by_cases h : g ∈ K
    · simp only [Set.indicator_of_mem h,f, Set.indicator_of_mem (show T.coord g ∈ B from h),
        ENNReal.ofReal_one]
    · simp only [Set.indicator_of_notMem h,f,
        Set.indicator_of_notMem (show T.coord g ∉ B from h),ENNReal.ofReal_zero]
  have h₂ : (fun t ↦ ENNReal.ofReal (f t * J t)) = B.indicator (fun t ↦ ENNReal.ofReal (J t)) := by
    funext t
    by_cases h : t ∈ B <;> simp [f,h]
  rw [h₁,h₂,lintegral_indicator hm,lintegral_indicator hb,setLIntegral_const,one_mul] at he
  exact he

theorem bounds (T : Cartan dg J) (hr : n = 1) {C : ℝ} (hc : 0 < C)
    (hu : ∀ t, J t ≤ C) (hl : ∀ t, (∀ i, 0 ≤ t i) → C ≤ J t)
    {R : ℝ} (hp : 0 < R) (hm : MeasurableSet {x | mass (T.coord x) ≤ R}) :
    C*R ≤ dg.real {x | mass (T.coord x) ≤ R} ∧
    dg.real {x | mass (T.coord x) ≤ R} ≤ 2*C*R := by
  subst n
  let B := {t : Coord 1 | mass t ≤ R}
  let P := Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) R)
  have hB : B = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-R) R) := by
    ext t
    simp [B,mass,Pi.le_def,Fin.forall_fin_one,abs_le]
  have hb : volume B = ENNReal.ofReal (2*R) := by
    rw [hB,volume_pi_pi]
    simp [Real.volume_Icc,two_mul]
  have hv : volume P = ENNReal.ofReal R := by
    unfold P
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hpb : P ⊆ B := by
    rw [hB]
    exact fun t ht i hi ↦ ⟨(neg_nonpos.mpr hp.le).trans (ht i hi).1,(ht i hi).2⟩
  have h₀ : ENNReal.ofReal (C*R) ≤ ∫⁻ t in B, ENNReal.ofReal (J t) := by
    calc
      _ = ∫⁻ (_ : Coord 1) in P, ENNReal.ofReal C := by
        rw [setLIntegral_const,hv,ENNReal.ofReal_mul hc.le]
      _ ≤ ∫⁻ t in P, ENNReal.ofReal (J t) := by
        apply setLIntegral_mono' (MeasurableSet.pi Set.countable_univ (fun _ _ ↦ measurableSet_Icc))
        exact fun t ht ↦ ENNReal.ofReal_le_ofReal (hl t fun i ↦ (ht i (Set.mem_univ _)).1)
      _ ≤ _ := lintegral_mono_set hpb
  have h₁ : (∫⁻ t in B, ENNReal.ofReal (J t)) ≤ ENNReal.ofReal (2*C*R) := by
    calc
      _ ≤ ∫⁻ (_ : Coord 1) in B, ENNReal.ofReal C :=
        lintegral_mono (fun t ↦ ENNReal.ofReal_le_ofReal (hu t))
      _ = _ := by
        rw [setLIntegral_const,hb,show 2*C*R = C*(2*R) by ring,ENNReal.ofReal_mul hc.le]
  rw [Measure.real,ball T R hm]
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hc.le hp.le),
    ENNReal.toReal_ofReal (show 0 ≤ 2*C*R by positivity)] using
      And.intro (ENNReal.toReal_mono hn h₀) (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁)

end BMSZ.Analysis.Positive.RegularPlane
