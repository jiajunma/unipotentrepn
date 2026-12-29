import CombUnipotent.Howe.ScaleParts
import CombUnipotent.Howe.WindowLimit

/-!
# Constant-coefficient limits of arbitrary rescaled words

Test against any family of continuous functionals dominated by the same
seminorm. If the undifferentiated coefficients converge, the limit for
a word of length m is the signed order-m derivative on the test function.
No derivative of the window contributes to this limit.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Filter Topology
open scoped SchwartzMap LineDeriv

variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]

section Words

variable [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The first letter acts first. -/
def product (D : Fin n → E →L[ℂ] E) : List (Fin n) → E →L[ℂ] E
  | [] => 1
  | j :: w => (product D w).comp (D j)

def jets : List (Fin n) → 𝓢(Box n, ℂ) → 𝓢(Box n, ℂ)
  | [], φ => φ
  | j :: w, φ => jets w (∂_{axis j} φ)

end Words

variable {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {c : Coordinates G B n}
  [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]
  [FirstCountableTopology E] [CompleteSpace E] {π : G →* (E →L[ℂ] E)}
  (hs : ∀ x, Continuous fun g ↦ π g x) (q : Controlled π)
  {D : Fin n → E →L[ℂ] E} {ι : Type*} {l : Filter ι} {r : ι → ℝ}
  {v : ι → E} {L : ι → E →L[ℂ] ℂ} {M : 𝓢(Box n, ℂ) → ℂ}

theorem window_limit (hr : Tendsto r l (𝓝 0))
    (hv : ∀ i, q.p (v i) = 1) (hL : ∀ i x, ‖L i x‖ ≤ q.p x)
    (hu : ∀ φ, Tendsto (fun i ↦ L i ((Window.unit c).smear hs (r i) φ (v i))) l (𝓝 (M φ)))
    (a : Window c) (φ : 𝓢(Box n, ℂ)) :
    Tendsto (fun i ↦ L i (a.smear hs (r i) φ (v i))) l (𝓝 (a.f 0 * M φ)) := by
  have he : Tendsto (fun i ↦ L i (a.smear hs (r i) φ (v i) -
      a.f 0 • (Window.unit c).smear hs (r i) φ (v i))) l (𝓝 0) := by
    apply squeeze_zero_norm _ ((a.error_limit q φ).comp hr)
    exact fun i ↦ (hL _ _).trans (a.error_estimate q φ hs (r i) (v i) (hv i))
  simpa only [map_sub, map_smul, smul_eq_mul, sub_add_cancel, zero_add] using
    he.add ((hu φ).const_mul (a.f 0))

theorem product_step [T2Space E] (hd : ∀ j, Generates π (c.d j) (D j))
    {r : ℝ} (hr : r ≠ 0) (y : E) (F : E →L[ℂ] ℂ) (a : Window c)
    (j : Fin n) (w : List (Fin n)) (φ : 𝓢(Box n, ℂ)) :
    (r:ℂ)^(j :: w).length * F (product D (j :: w) (a.smear hs r φ y)) =
      -∑ k, ((r:ℂ)^w.length * F (product D w ((a.mul (axis j) k).smear hs r (∂_{axis k} φ) y)) +
        (r:ℂ) * ((r:ℂ)^w.length * F (product D w
          (((a.mul (axis j) k).diff (axis k)).smear hs r φ y)))) := by
  have he := a.scaled_generator hs hd hr φ y (axis j)
  rw [derived_axis] at he
  rw [List.length_cons, pow_succ, mul_assoc]
  change _ * ((r:ℂ) * F (product D w (D j (a.smear hs r φ y)))) = _
  rw [← smul_eq_mul (r:ℂ), ← map_smul, ← map_smul, he, map_neg, map_neg, map_sum, map_sum,
    mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_add, map_smul, smul_eq_mul]; ring

theorem scaled_word [T2Space E] (hd : ∀ j, Generates π (c.d j) (D j))
    (hr : Tendsto r l (𝓝 0)) (hn : ∀ᶠ i in l, r i ≠ 0)
    (hv : ∀ i, q.p (v i) = 1) (hL : ∀ i x, ‖L i x‖ ≤ q.p x)
    (hu : ∀ φ, Tendsto (fun i ↦ L i ((Window.unit c).smear hs (r i) φ (v i))) l (𝓝 (M φ)))
    (a : Window c) (φ : 𝓢(Box n, ℂ)) (w : List (Fin n)) :
    Tendsto (fun i ↦ (r i : ℂ)^w.length * L i (product D w (a.smear hs (r i) φ (v i)))) l
      (𝓝 (a.f 0 * (-1)^w.length * M (jets w φ))) := by
  induction w generalizing a φ with
  | nil =>
    simpa only [List.length_nil, pow_zero, mul_one, one_mul, product, one_apply_eq_self, jets]
      using window_limit hs q hr hv hL hu a φ
  | cons j w ih =>
    have ht : Tendsto (fun i ↦ (r i : ℂ)) l (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto _).comp hr
    have he := (tendsto_finsetSum Finset.univ fun k _ ↦
      (ih (a.mul (axis j) k) (∂_{axis k} φ)).add
        (ht.mul (ih ((a.mul (axis j) k).diff (axis k)) φ))).neg
    have hEq := hn.mono fun i hi ↦ (product_step hs hd hi (v i) (L i) a j w φ).symm
    apply Tendsto.congr' hEq
    simpa [Window.mul_zero, axis, Pi.single_apply, apply_ite Complex.ofReal, ite_mul, mul_ite, jets, pow_succ, mul_assoc] using he

end BMSZ.Howe.Scale
