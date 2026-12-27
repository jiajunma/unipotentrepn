import CombUnipotent.Analysis.OpenCellCompactHaarAverage

/-! # Products of a list of directions in basis order -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixBox
open scoped Pointwise
open ContinuousLinearMap
variable {K W E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : K →* (W →L[ℝ] W)} {n : ℕ}


def word : ∀ {n : ℕ}, (Fin n → ℝ → K) → (Fin n → ℝ) → K
  | 0, _, _ => 1
  | n+1, d, x => d 0 (x 0) * word (fun i : Fin n ↦ d i.succ) (fun i ↦ x i.succ)

omit [IsTopologicalGroup K] in
theorem zero (d : Fin n → ℝ → K) (hd : ∀ i, Direction (d i)) :
    word d 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change d 0 0 * word (fun i : Fin n ↦ d i.succ) 0 = 1
    rw [(hd 0).zero,ih _ (fun _ ↦ hd _),one_mul]

theorem cont (d : Fin n → ℝ → K) (hd : ∀ i, Direction (d i)) :
    Continuous (word d) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun x : Fin (n+1) → ℝ ↦
      d 0 (x 0) * word (fun i : Fin n ↦ d i.succ) (fun i ↦ x i.succ))
    exact ((hd 0).cont.comp (continuous_apply 0)).mul
      ((ih (fun i : Fin n ↦ d i.succ) (fun i ↦ hd i.succ)).comp
        (continuous_pi fun _ ↦ continuous_apply _))

omit [IsTopologicalGroup K] in
theorem smooth (hT : Continuous T) (d : Fin n → ℝ → K) (hd : ∀ i, Direction (d i)) :
    ContDiff ℝ ∞ (T ∘ word d) := by
  induction n with
  | zero => simp only [Function.comp_def,word]; exact contDiff_const
  | succ n ih =>
    simp only [Function.comp_def,word,map_mul]
    exact ((OneParam.smooth T hT (hd 0)).comp (contDiff_apply ℝ (fun _ : Fin (n+1) ↦ ℝ) 0)).mul
      ((ih (fun i : Fin n ↦ d i.succ) (fun i ↦ hd i.succ)).comp
        (contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ _ _))

omit [IsTopologicalGroup K] in
theorem deriv (T : K →* (W →L[ℝ] W)) (d : Fin n → ℝ → K) (hd : ∀ i, Direction (d i))
    (X : Fin n → W →L[ℝ] W) (hx : ∀ i t, T (d i t) = NormedSpace.exp (t • X i))
    (L : Fin n → E →L[ℝ] ℝ) :
    HasStrictFDerivAt (fun z : E ↦ T (word d (fun i ↦ L i z)))
      (∑ i, (toSpanSingleton ℝ (X i)).comp (L i)) 0 := by
  induction n with
  | zero =>
    simp only [word,Fin.sum_univ_zero]
    exact hasStrictFDerivAt_const _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    let d' := fun i : Fin n ↦ d i.succ
    let t := fun z ↦ T (word d' (fun i ↦ L i.succ z))
    have he : (fun z ↦ T (word d (fun i ↦ L i z))) = (fun z ↦ T (d 0 (L 0 z))) * t :=
      funext fun _ ↦ map_mul T _ _
    rw [he]
    apply Diagonal.Forms.clm_product _ _ _ _
      (OneParam.direction_derivative T (hx 0) (L 0))
      (ih d' (fun i ↦ hd i.succ) _ (fun i ↦ hx i.succ) (fun i ↦ L i.succ))
    · simp [(hd 0).zero]
    · simp only [map_zero]
      exact (congrArg T (zero d' (fun i ↦ hd i.succ))).trans (map_one T)

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
