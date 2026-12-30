import CombUnipotent.Theory.JAMSMassBalance

/-! # The finite sum of absorbed derivatives and the uniform exponent -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem mass_all_finite {G : Type} [MeasurableSpace G] (μ : Measure G) (w : G → ℝ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (u : G → V) (d : ℕ) (h0 : MassFinite μ
    w (B 0) u) (h : ∀ k, MassFinite μ w (B k) u → MassFinite μ w (B (k+1)) u ∧ ((k:ℝ)+1)*massTotal
    μ w (B (k+1)) u ≤ (((k:ℝ)+1)+(d:ℝ))*massTotal μ w (B k) u) :
    ∀ k, MassFinite μ w (B k) u := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => exact (h k ih).1

theorem mass_array_estimate {G : Type} [MeasurableSpace G] (μ : Measure G) {p q : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) (R F : Fin p → Fin q → Module.End ℂ V) (N :
    ℝ) (u : G → V) (s : G → ℝ) (T : ℝ) (hi : ∀ i j, Integrable (fun g ↦ s g ^ 2 * massDifference N
    B (R i j) (F i j) u g) μ) (hu : ∀ i j, (∫ g, s g ^ 2 * massDifference N B (R i j) (F i j) u g
    ∂μ) ≤ T) :
    (∫ g, s g ^ 2 * (∑ i, ∑ j, massDifference N B (R i j) (F i j) u g) ∂μ) ≤ ((p:ℝ)*(q:ℝ)) * T
      := by
  exact mass_sum_bound μ s (fun i j ↦ massDifference N B (R i j) (F i j) u) hi hu

theorem mass_choose_exponent (p q : ℕ) (C : ℝ) :
    ∃ d : ℕ, (1+2*(2 * ((max p q : ℕ):ℝ) + ((max p q : ℕ):ℝ)^2)+4*((p:ℝ)*(q:ℝ))*C^2) ≤ (d:ℝ) := by
  exact mass_natural_exponent p q (4*((p:ℝ)*(q:ℝ))*C^2) (by positivity)

theorem mass_collect_weights (p q k : ℕ) (C : ℝ) {I J A : ℝ} (ha : A ≤ I) (h :
    (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1)*J - 2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2) *
    (ladderWeight p q k + (q:ℝ)/2))*A ≤ ((p:ℝ)*(q:ℝ))*(4*C^2*((k:ℝ)+1)^2*I)) :
    (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1)*J ≤ (2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2) *
      (ladderWeight p q k + (q:ℝ)/2)) + (4*((p:ℝ)*(q:ℝ))*C^2)*((k:ℝ)+1)^2)*I := by exact mass_collect_terms (mul_nonneg (by positivity) (reverse_factor_nonneg p q k)) ha h

theorem mass_cut_recurrence (p q k : ℕ) (C : ℝ) (d : ℕ) (hd : (1+2*(2 * ((max p q : ℕ):ℝ) + ((max p
    q : ℕ):ℝ)^2)+4*((p:ℝ)*(q:ℝ))*C^2) ≤ (d:ℝ)) {I J : ℝ} (hi : 0 ≤ I) (h :
    (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1)*J ≤ (2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2) *
    (ladderWeight p q k + (q:ℝ)/2)) + (4*((p:ℝ)*(q:ℝ))*C^2)*((k:ℝ)+1)^2)*I) :
    J ≤ ((((k:ℝ)+1)+(d:ℝ))*I)/((k:ℝ)+1) := by
  exact mass_reduce_cutoff p q k (4*((p:ℝ)*(q:ℝ))*C^2) (by positivity) d hd hi h

theorem mass_diagonal_forward {G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] {p q : ℕ} (F :
    Fin p → Fin q → Module.End ℂ V) (B : Positive.Form V) (k : ℕ) (u : G → V) (g : G) :
    (∑ i, ∑ j, massDiagonal (ladderForm F B k) (F i j ∘ u) g) = ladderFactor p q (k+1) *
      massDiagonal (ladderForm F B (k+1)) u g := by exact mass_successor_diagonal F B k (u g)

theorem mass_difference_algebra (N c d t r f z : ℝ) (hz : z = c*t) (hf : f = -d*r) :
    (2*N-1)*z+2*N*f = (2*N-1)*c*t - 2*N*d*r := by
  rw [hz, hf]
  ring

theorem mass_difference_sum {G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] {p q : ℕ} (B :
    Positive.Form V) (R F : Fin p → Fin q → Module.End ℂ V) (N : ℝ) (u : G → V) (g : G) :
    (∑ i, ∑ j, massDifference N B (R i j) (F i j) u g) = (2*N-1)*(∑ i, ∑ j, massDiagonal B (F i
      j ∘ u) g) + 2*N*(∑ i, ∑ j, (B (u g) (F i j (R i j (u g)))).re) := by
  unfold massDifference
  exact mass_sum_scalar N
    (fun i j ↦ (massVelocity B (F i j) (R i j + F i j) u g).re +
      (massVelocity B (F i j) (Complex.I • (R i j - F i j)) u g).im)
    (fun i j ↦ massDiagonal B (F i j ∘ u) g)
    (fun i j ↦ (B (u g) (F i j (R i j (u g)))).re)
    (fun i j ↦ mass_velocity_value B (R i j) (F i j) u g)

theorem mass_identity_integral {G : Type} [MeasurableSpace G] (μ : Measure G) {V : Type}
    [AddCommGroup V] [Module ℂ V] (s : G → ℝ) (B D : Positive.Form V) (u : G → V) (M N : ℝ) (hB :
    MassFinite μ s B u) (hD : MassFinite μ s D u) (f : G → ℝ) (hf : ∀ g, f g = M * massDiagonal B u
    g - N * massDiagonal D u g) :
    (∫ g, s g ^ 2 * f g ∂μ) = M*massTotal μ s B u - N*massTotal μ s D u := by
  simp only [hf]
  exact mass_bound_left μ s (massDiagonal B u) (massDiagonal D u) M N hB hD

theorem mass_uniform_iteration {G : Type} [MeasurableSpace G] (μ : Measure G) (w : G → ℝ) {V :
    Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (u : G → V) (d : ℕ) (hp : ∀ k, 0
    ≤ massTotal μ w (B k) u) (hf : ∀ k, MassFinite μ w (B k) u) (h : ∀ k, MassFinite μ w (B k) u →
    MassFinite μ w (B (k+1)) u ∧ ((k:ℝ)+1)*massTotal μ w (B (k+1)) u ≤ (((k:ℝ)+1)+(d:ℝ))*massTotal
    μ w (B k) u) :
    ∀ k, MassFinite μ w (B k) u ∧ massTotal μ w (B k) u ≤ ((k:ℝ)+1)^d * massTotal μ w (B 0) u := by
  intro k
  exact ⟨hf k, mass_iteration (fun j ↦ massTotal μ w (B j) u) hp d (fun j ↦ (h j (hf j)).2) k⟩

theorem mass_untruncated_step  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {V : Type} [AddCommGroup V] [Module ℂ
    V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] {B : Positive.Form V}
    (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hb : ∀ x, Positive.Nonnegative (B x x)) {u : G →
    V} (hu : Continuous u) (k : ℕ) (d : ℕ) {I : ℝ} (hi : 0 ≤ I) (h : ∀ δ : ℝ, 0 < δ → massTotal μ
    (cutWeight w δ) B u ≤ ((((k:ℝ)+1)+(d:ℝ))*I)/((k:ℝ)+1)) :
    MassFinite μ w B u ∧ ((k:ℝ)+1)*massTotal μ w B u ≤ (((k:ℝ)+1)+(d:ℝ))*I := by
  obtain ⟨hfin, hbound⟩ := mass_cutoff_removal μ hw hp hk (mass_diagonal_continuous hc hu) (mass_diagonal_nonneg hb u) (by positivity : 0 ≤ (((k : ℝ) + 1 + (d : ℝ)) * I) / ((k : ℝ) + 1)) h
  refine ⟨hfin, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hbound

end BMSZ.Theory.Paper.JAMS
