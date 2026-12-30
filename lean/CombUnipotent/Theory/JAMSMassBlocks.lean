import CombUnipotent.Theory.JAMSMassEstimates

/-! # The two block directions and their total integral -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem mass_block_integral {G : Type} [MeasurableSpace G] (μ : Measure G) {p q n : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin
    q → Fin n} (hm : Minors (unshift E)) (hab : ∀ i j, a i ≠ b j) (ht : blockSum E b = -blockSum E
    a) (B : Positive.Form V) (k : ℕ) (hk : ∀ x y, (ladderForm (fun i j ↦ E (b j) (a i)) B k) x
    (blockSum E a y) = (ladderWeight p q k : ℂ) * (ladderForm (fun i j ↦ E (b j) (a i)) B k) x y)
    (u : G → V) (s : G → ℝ) (hf : MassFinite μ s (ladderForm (fun i j ↦ E (b j) (a i)) B k) u) (hg
    : MassFinite μ s (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u) :
    (∫ g, s g ^ 2 * (∑ i, ∑ j, massDifference ((k:ℝ)+1) (ladderForm (fun i j ↦ E (b j) (a i)) B
      k) (E (a i) (b j)) (E (b j) (a i)) u g) ∂μ) = (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1) *
      massTotal μ s (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u -
      2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2)) * massTotal
      μ s (ladderForm (fun i j ↦ E (b j) (a i)) B k) u := by
  exact mass_integrate_identity (E:=E) (a:=a) (b:=b) μ B k u s hf hg (mass_ladder_identity hm hab ht B k hk u)

theorem mass_both_levels  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hδ : 0 < δ) {p q n : ℕ} {V :
    Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin
    n} (B : Positive.Form V) (h : ∀ k, LadderLevel E a b k (ladderForm (fun i j ↦ E (b j) (a i)) B
    k)) {u : G → V} (hu : Continuous u) (k : ℕ) :
    MassFinite μ (cutWeight w δ) (ladderForm (fun i j ↦ E (b j) (a i)) B k) u ∧ MassFinite μ
      (cutWeight w δ) (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u := by
  exact mass_finite_both μ hw hp hk hδ (h k).1 (h (k+1)).1 hu

theorem mass_integrate_lines  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hδ : 0 < δ) {C : ℝ} (hC : 0 ≤
    C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) {B : Positive.Form X.V} (hc :
    Continuous fun z : X.V × X.V ↦ B z.1 z.2) (hb : ∀ x, Positive.Nonnegative (B x x)) {p q : ℕ} (R
    F : Fin p → Fin q → Module.End ℂ X.V) (hr : ∀ i j, Continuous (R i j)) (hf : ∀ i j, Continuous
    (F i j)) (hP : ∀ i j, MassLine X w C (R i j + F i j)) (hQ : ∀ i j, MassLine X w C (Complex.I •
    (R i j - F i j))) (v : X.V) (N : ℝ) (hN : 0 ≤ N) (hi : MassFinite μ w B (fun g ↦ X.act g v)) :
    (∫ g, cutWeight w δ g ^ 2 * (∑ i, ∑ j, massDifference N B (R i j) (F i j) (fun g ↦ X.act g
      v) g) ∂μ) ≤ ((p:ℝ)*(q:ℝ)) * (4*C^2*N^2 * massTotal μ w B (fun g ↦ X.act g v)) := by
  exact mass_sum_estimate μ hw hp hk hδ hc (ho v) R F hr hf N _
    (fun i j ↦ mass_single_estimate μ hw hp hk hδ hC ho hc hb (R i j) (F i j)
      (hr i j) (hf i j) (hP i j) (hQ i j) v N hN hi)

theorem mass_ladder_iteration {G : Type} [MeasurableSpace G] (μ : Measure G) (w : G → ℝ) {p q n :
    ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin
    n} (B : Positive.Form V) (h : ∀ k, LadderLevel E a b k (ladderForm (fun i j ↦ E (b j) (a i)) B
    k)) (u : G → V) (d : ℕ) (h0 : MassFinite μ w B u) (ha : ∀ k, MassFinite μ w (ladderForm (fun i
    j ↦ E (b j) (a i)) B k) u → MassFinite μ w (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u ∧
    ((k:ℝ)+1)*massTotal μ w (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u ≤
    (((k:ℝ)+1)+(d:ℝ))*massTotal μ w (ladderForm (fun i j ↦ E (b j) (a i)) B k) u) :
    ∀ k, MassFinite μ w (ladderForm (fun i j ↦ E (b j) (a i)) B k) u ∧ massTotal μ w (ladderForm
      (fun i j ↦ E (b j) (a i)) B k) u ≤ ((k:ℝ)+1)^d * massTotal μ w B u := by
  let F := fun i j ↦ E (b j) (a i)
  have hf : MassFinite μ w (ladderForm F B 0) u := by
    rw [ladderForm]
    exact h0
  have ht := mass_iterated_total μ w (ladderForm F B) u d (fun k ↦ (h k).2.1) hf ha
  rw [show ladderForm F B 0 = B by rw [ladderForm]] at ht
  exact ht

theorem mass_next_finite  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {p q n : ℕ} {V : Type} [AddCommGroup
    V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] {E : Fin n
    → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (B : Positive.Form V) (h : ∀
    k, LadderLevel E a b k (ladderForm (fun i j ↦ E (b j) (a i)) B k)) {u : G → V} (hu : Continuous
    u) (k : ℕ) (d : ℕ) (hi : MassFinite μ w (ladderForm (fun i j ↦ E (b j) (a i)) B k) u) (hcut : ∀
    δ : ℝ, 0 < δ → massTotal μ (cutWeight w δ) (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u ≤
    ((((k:ℝ)+1)+(d:ℝ))*massTotal μ w (ladderForm (fun i j ↦ E (b j) (a i)) B k) u)/((k:ℝ)+1)) :
    MassFinite μ w (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u ∧ ((k:ℝ)+1)*massTotal μ w
      (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u ≤ (((k:ℝ)+1)+(d:ℝ))*massTotal μ w
      (ladderForm (fun i j ↦ E (b j) (a i)) B k) u := by
  exact mass_untruncated_step μ hw hp hk (h (k+1)).1 (h (k+1)).2.1 hu k d
    (mass_total_nonnegative μ w (h k).2.1 u) hcut

theorem mass_truncated_bound  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {p q n : ℕ} {V : Type} [AddCommGroup
    V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] {E : Fin n
    → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (B : Positive.Form V) (h : ∀
    k, LadderLevel E a b k (ladderForm (fun i j ↦ E (b j) (a i)) B k)) {u : G → V} (hu : Continuous
    u) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (d : ℕ) (hd : (1+2*(2 * ((max p q : ℕ):ℝ) + ((max p q :
    ℕ):ℝ)^2)+4*((p:ℝ)*(q:ℝ))*C^2) ≤ (d:ℝ)) (hi : MassFinite μ w (ladderForm (fun i j ↦ E (b j) (a
    i)) B k) u) (hres : (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1) * massTotal μ (cutWeight w δ)
    (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u - 2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2)
    * (ladderWeight p q k + (q:ℝ)/2)) * massTotal μ (cutWeight w δ) (ladderForm (fun i j ↦ E (b j)
    (a i)) B k) u ≤ ((p:ℝ)*(q:ℝ)) * (4*C^2*((k:ℝ)+1)^2*massTotal μ w (ladderForm (fun i j ↦ E (b j)
    (a i)) B k) u)) :
    massTotal μ (cutWeight w δ) (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u ≤
      ((((k:ℝ)+1)+(d:ℝ))*massTotal μ w (ladderForm (fun i j ↦ E (b j) (a i)) B k) u)/((k:ℝ)+1)
      := by
  obtain ⟨hc, hb, _⟩ := mass_ladder_properties B k (h k)
  obtain ⟨hn, ht⟩ := mass_total_interval μ hw hp hk hδ hc hb hu hi
  exact mass_truncated_scalar p q k C d hd hn ht hres

theorem mass_weighted_dominance  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ
    V] {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hb : ∀ x,
    Positive.Nonnegative (B x x)) {u : G → V} (hu : Continuous u) {T : G → ℝ} (hi : Integrable T μ)
    (hle : ∀ g, w g ^ 2 * massDiagonal B u g ≤ T g) :
    MassFinite μ w B u ∧ massTotal μ w B u ≤ ∫ g, T g ∂μ := by
  have hm := (hw.pow 2).mul (mass_diagonal_continuous hc hu)
  have hu' : Integrable (fun g ↦ w g ^ 2 * massDiagonal B u g) μ :=
    hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (mass_diagonal_nonneg hb u g))]
      exact hle g)
  exact ⟨hu', integral_mono hu' hi hle⟩

end BMSZ.Theory.Paper.JAMS
