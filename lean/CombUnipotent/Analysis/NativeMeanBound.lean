import CombUnipotent.Analysis.NativeAverageSquare

/-! # Removing the vector-dependent bound after compact averaging -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] {dk : Measure K} [dk.IsHaarMeasure]
  [IsProbabilityMeasure dk] [dk.IsInvInvariant]

structure MeanMajorant (dk : Measure K) (B : G → ℝ) : Prop where
  cont : Continuous B
  pos : ∀ g, 0 < B g
  radial : ∀ g (s : K × K), B (compactPair g s) = B g
  mean : ∀ g, (∫ k : K, B (g⁻¹ * k * g) ∂dk) ≤ (B g)^2

variable {B : G → ℝ} {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : G →* (E →L[ℂ] E)} {A : Form E}

theorem UnitaryForm.doubleMean_bound (U : UnitaryForm (fun g ↦ π g) A)
    (hπ : ∀ x, Continuous fun g ↦ π g x) (M : MeanMajorant dk B) (x : E) {c : ℝ}
    (hc : ∀ g, absCoeff π A x g ≤ c * B g) (g : G) :
    doubleMean dk (absCoeff π A x) g ≤ (A x x).re * B g := by
  have hf := absCoeff_cont U hπ x
  have hi (a : G) : Integrable (fun s : K × K ↦ absCoeff π A x (compactPair a s))
      (dk.prod dk) := by
    apply compactMean_int
    apply hf.comp
    unfold compactPair
    fun_prop
  apply bound_of_sq M.pos (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (U.nonneg x) (c := c) _ _ g
  · intro a
    have h := integral_mono (hi a) (integrable_const (c * B a))
      (fun s ↦ (hc _).trans_eq (congrArg (c * ·) (M.radial a s)))
    simpa only [absCoeff, integral_const, probReal_univ, one_smul] using h
  intro L hL h a
  have ht : Continuous (fun k : K ↦ a⁻¹ * k * a) := by fun_prop
  apply (U.doubleMean_sq dk hπ x a).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (U.nonneg x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (M.mean a) hL)
  rw [← integral_const_mul]
  exact integral_mono (compactMean_int ((doubleMean_cont dk hf).comp ht))
    (compactMean_int (continuous_const.mul (M.cont.comp ht))) fun k ↦ h _

end BMSZ.Analysis.Positive
