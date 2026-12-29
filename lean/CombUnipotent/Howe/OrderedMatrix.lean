import CombUnipotent.Analysis.OpenCellCompactHaarWord
import CombUnipotent.Analysis.CartanPatchProjection

/-!
# Matrix coordinates on finite covers

The real derivative of an ordered product of exponentials is the sum
of the corresponding tangent vectors at the origin. Inverse differences
on the matrix quotient provide a linear projection separating nearby
elements, even when the covering group has several components.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Compact Filter Topology NormedSpace ContinuousLinearMap
open scoped ContDiff

abbrev Box (n : ℕ) := Fin n → ℝ

def axis {n : ℕ} (j : Fin n) : Box n := Pi.single j 1

theorem sum_axes {n : ℕ} (x : Box n) : ∑ j, x j • axis j = x := by
  ext i
  simp [axis, Finset.sum_apply, Pi.single_apply]

variable {G B : Type} [Group G] [TopologicalSpace G] [NormedRing B] [NormedAlgebra ℝ B]
  [FiniteDimensional ℝ B] {n : ℕ}

omit [TopologicalSpace G] in
theorem word_smooth (T : G →* B) (d : Fin n → ℝ → G) (X : Fin n → B)
    (he : ∀ j t, T (d j t) = exp (t • X j)) : ContDiff ℝ ∞ (T ∘ MatrixBox.word d) := by
  have := FiniteDimensional.completeSpace ℝ B
  have hex : ContDiff ℝ ∞ (exp : B → B) :=
    (show AnalyticOnNhd ℝ (exp : B → B) Set.univ from fun _ _ ↦ exp_analytic _).contDiff
  induction n with
  | zero => simp only [Function.comp_def, MatrixBox.word]; exact contDiff_const
  | succ n ih =>
    simp only [Function.comp_def, MatrixBox.word, map_mul, he]
    exact (hex.comp ((contDiff_apply ℝ (fun _ : Fin (n+1) ↦ ℝ) 0).smul contDiff_const)).mul
      ((ih (fun i : Fin n ↦ d i.succ) (fun i ↦ X i.succ) (fun i ↦ he i.succ)).comp
        (contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ _ _))

theorem word_tangent {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : G →* B) (d : Fin n → ℝ → G) (hd : ∀ i, Direction (d i))
    (X : Fin n → B) (he : ∀ j t, T (d j t) = exp (t • X j))
    (L : Fin n → Z →L[ℝ] ℝ) :
    HasStrictFDerivAt (fun z ↦ T (MatrixBox.word d (fun i ↦ L i z)))
      (∑ i, (toSpanSingleton ℝ (X i)).comp (L i)) 0 := by
  have := FiniteDimensional.completeSpace ℝ B
  induction n with
  | zero =>
    simp only [MatrixBox.word, Fin.sum_univ_zero]
    exact hasStrictFDerivAt_const _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    let d' (j : Fin n) := d j.succ
    let f (z : Z) := T (d 0 (L 0 z))
    let g (z : Z) := T (MatrixBox.word d' (fun i ↦ L i.succ z))
    have hf : HasStrictFDerivAt f ((toSpanSingleton ℝ (X 0)).comp (L 0)) 0 := by
      have hg := (hasStrictDerivAt_exp_smul_const (X 0) (0:ℝ)).hasStrictFDerivAt
      rw [zero_smul, exp_zero, one_mul, ← map_zero (L 0)] at hg
      simp only [f, he]
      exact hg.comp 0 (L 0).hasStrictFDerivAt
    have h₁ : f 0 = 1 := by simp [f, (hd 0).zero]
    have h₂ : T (MatrixBox.word d' (fun _ ↦ 0)) = 1 :=
      (congrArg T (MatrixBox.zero d' (fun i ↦ hd i.succ))).trans (map_one T)
    have hg := ih d' (fun i ↦ hd i.succ) _ (fun i ↦ he i.succ) (fun i ↦ L i.succ)
    have hfg : (fun z ↦ T (MatrixBox.word d (fun j ↦ L j z))) = f*g := funext fun _ ↦ map_mul T _ _
    rw [hfg]
    apply (hf.mul' hg).congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    simp [h₁, h₂, add_comm]

/-- Linear coordinates on the real Lie algebra inside the matrix algebra. -/
structure Coordinates (G B : Type) [Group G] [TopologicalSpace G] [NormedRing B]
    [NormedAlgebra ℝ B] (n : ℕ) where
  T : G →* B
  cont : Continuous T
  L : Box n →L[ℝ] B
  P : B →L[ℝ] Box n
  left : ∀ x, P (L x) = x
  local_inj : ∃ s ∈ 𝓝 (1:G), Set.InjOn (P ∘ T) s
  lines : ∀ x, ∃ d : ℝ → G, Direction d ∧ ∀ t, T (d t) = exp (t • L x)
  stable : ∀ g x, T g * L x * T g⁻¹ ∈ Set.range L

namespace Coordinates

variable (c : Coordinates G B n)

def line (x : Box n) : ℝ → G := (c.lines x).choose

omit [FiniteDimensional ℝ B] in
theorem dir (x : Box n) : Direction (c.line x) := (c.lines x).choose_spec.1

omit [FiniteDimensional ℝ B] in
theorem spec (x : Box n) (t : ℝ) : c.T (c.line x t) = exp (t • c.L x) :=
  (c.lines x).choose_spec.2 t

def d (j : Fin n) := c.line (axis j)

abbrev word := MatrixBox.word c.d

omit [FiniteDimensional ℝ B] in
theorem zero : c.word 0 = 1 := MatrixBox.zero c.d (fun j ↦ c.dir (axis j))

theorem smooth : ContDiff ℝ ∞ (c.T ∘ c.word) :=
  word_smooth c.T c.d _ (fun j ↦ c.spec (axis j))

theorem tangent : HasStrictFDerivAt (c.T ∘ c.word) c.L 0 := by
  apply (word_tangent c.T c.d (fun j ↦ c.dir (axis j)) _ (fun j ↦ c.spec (axis j))
    (fun j ↦ proj j)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  simpa only [sum_apply, comp_apply, toSpanSingleton_apply, proj_apply, map_sum, map_smul]
    using congrArg c.L (sum_axes x)

def frame : Extension.MatrixFrame c.T c.word where
  proj := c.P
  rank := ContinuousLinearEquiv.refl ℝ _
  local_inj := c.local_inj
  tangent := (c.P.hasStrictFDerivAt.comp 0 c.tangent).congr_fderiv
    (ContinuousLinearMap.ext c.left)

end Coordinates
end BMSZ.Howe.Scale
