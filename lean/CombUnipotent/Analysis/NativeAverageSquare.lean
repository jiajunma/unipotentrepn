import CombUnipotent.Analysis.NativeDoubleMean

/-! # The mean inequality and its uniform comparison constant -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] (dk : Measure K) [dk.IsHaarMeasure]
  [IsProbabilityMeasure dk] [dk.IsInvInvariant]

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {π : G →* (E →L[ℂ] E)} {A : Form E}

def absCoeff (π : G →* (E →L[ℂ] E)) (A : Form E) (x : E) (g : G) :=
  ‖A x (π g x)‖

variable (U : UnitaryForm (fun g ↦ π g) A) (hπ : ∀ x, Continuous fun g ↦ π g x)
include U hπ

omit [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
theorem absCoeff_cont (x : E) : Continuous (absCoeff π A x) :=
  (U.continuous.comp (continuous_const.prodMk (hπ x))).norm

theorem UnitaryForm.doubleMean_sq [IsTopologicalAddGroup E] (x : E) (g : G) :
    (doubleMean dk (absCoeff π A x) g)^2 ≤
      (A x x).re * ∫ k : K, doubleMean dk (absCoeff π A x) (g⁻¹ * k * g) ∂dk := by
  let D := U.space
  let T (a : G) := D.embed (π a x)
  have hT : Continuous T := (D.continuous U).comp (hπ x)
  have he (a b : G) : ‖inner ℂ (T a) (T b)‖ = absCoeff π A x (a⁻¹ * b) := by
    unfold T absCoeff
    rw [D.pair, ← U.invariant a x (π (a⁻¹ * b) x)]
    change ‖A (π a x) (π b x)‖ = ‖A (π a x) ((π a * π (a⁻¹ * b)) x)‖
    rw [← map_mul, mul_inv_cancel_left]
  have hc : Continuous (fun s : K × K ↦ T (compactPair g s)) := by
    unfold compactPair
    fun_prop
  have hi : Integrable (fun p : (K × K) × (K × K) ↦
      ‖inner ℂ (T (compactPair g p.1)) (T (compactPair g p.2))‖)
      ((dk.prod dk).prod (dk.prod dk)) :=
    compactMean_int ((hc.comp continuous_fst).inner (𝕜 := ℂ) (hc.comp continuous_snd)).norm
  have h := square_average (D.embed x) (compactMean_int hc) hi.integral_prod_left
  rw [← compactPair_identity dk (absCoeff_cont U hπ x) g]
  simp only [he, D.norm] at h
  simpa only [doubleMean, absCoeff, T, D.pair] using h

end

/-- The individual constant in a coefficient estimate disappears after
applying the mean inequality to its optimal value. -/
theorem bound_of_sq {X : Type} [Nonempty X] {f B : X → ℝ} {c a : ℝ}
    (hp : ∀ x, 0 < B x) (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a)
    (hc : ∀ x, f x ≤ c * B x)
    (hs : ∀ L : ℝ, 0 ≤ L → (∀ x, f x ≤ L * B x) → ∀ x, (f x)^2 ≤ a * L * (B x)^2)
    (x : X) : f x ≤ a * B x := by
  let S := Set.range (fun z ↦ f z / B z)
  let L := sSup S
  have hb : BddAbove S := ⟨c, by
    rintro _ ⟨y, rfl⟩
    exact (div_le_iff₀ (hp y)).mpr (hc y)⟩
  have hl (y : X) : f y ≤ L * B y := (div_le_iff₀ (hp y)).mp
    (le_csSup hb (Set.mem_range_self y))
  have hn : 0 ≤ L := nonneg_of_mul_nonneg_left ((hf x).trans (hl x)) (hp x)
  have hroot : L ≤ Real.sqrt (a * L) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨y, rfl⟩
    apply (div_le_iff₀ (hp y)).mpr
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hp y).le)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hn)]
    exact hs L hn hl y
  have ht := Real.sq_sqrt (mul_nonneg ha hn)
  have hl' := pow_le_pow_left₀ hn hroot 2
  have hla : L ≤ a := by
    rw [ht] at hl'
    by_contra! h
    nlinarith
  exact (hl x).trans (mul_le_mul_of_nonneg_right hla (hp x).le)

end BMSZ.Analysis.Positive
