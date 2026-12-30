import CombUnipotent.Theory.JAMSMassAbsorption
import CombUnipotent.Theory.JAMSMassSums

/-! # From the two derivative directions to the integrated block identity -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem mass_entries_continuous {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] {E : Fin n → Fin n → Module.End ℂ V} (he : ∀ i j, Continuous (E i j)) (a :
    Fin p → Fin n) (b : Fin q → Fin n) :
    (∀ i j, Continuous (E (a i) (b j))) ∧ (∀ i j, Continuous (E (b j) (a i))) := by
  exact ⟨fun i j ↦ he _ _, fun i j ↦ he _ _⟩

theorem mass_finite_both  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ
    V] {B D : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (he : Continuous fun z :
    V × V ↦ D z.1 z.2) {u : G → V} (hu : Continuous u) :
    MassFinite μ (cutWeight w δ) B u ∧ MassFinite μ (cutWeight w δ) D u := by
  exact ⟨mass_finite_cut μ hw hp hk hd hc hu, mass_finite_cut μ hw hp hk hd he hu⟩

theorem mass_integrate_identity {G : Type} [MeasurableSpace G] (μ : Measure G) {p q n : ℕ} {V :
    Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b
    : Fin q → Fin n} (B : Positive.Form V) (k : ℕ) (u : G → V) (s : G → ℝ) (hf : MassFinite μ s
    (ladderForm (fun i j ↦ E (b j) (a i)) B k) u) (hg : MassFinite μ s (ladderForm (fun i j ↦ E (b
    j) (a i)) B (k+1)) u) (h : ∀ g, (∑ i, ∑ j, massDifference ((k:ℝ)+1) (ladderForm (fun i j ↦ E (b
    j) (a i)) B k) (E (a i) (b j)) (E (b j) (a i)) u g) = (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1) *
    massDiagonal (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u g - 2*((k:ℝ)+1)*((ladderWeight p
    q k + (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2)) * massDiagonal (ladderForm (fun i j ↦ E (b j)
    (a i)) B k) u g) :
    (∫ g, s g ^ 2 * (∑ i, ∑ j, massDifference ((k:ℝ)+1) (ladderForm (fun i j ↦ E (b j) (a i)) B
      k) (E (a i) (b j)) (E (b j) (a i)) u g) ∂μ) = (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1) *
      massTotal μ s (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u -
      2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2)) * massTotal
      μ s (ladderForm (fun i j ↦ E (b j) (a i)) B k) u := by
  exact mass_identity_integral μ s (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) (ladderForm (fun i j ↦ E (b j) (a i)) B k) u ((2*((k:ℝ)+1)-1)*ladderFactor p q (k+1)) (2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2))) hg hf (fun g ↦ (∑ i, ∑ j, massDifference ((k:ℝ)+1) (ladderForm (fun i j ↦ E (b j) (a i)) B k) (E (a i) (b j)) (E (b j) (a i)) u g)) h

theorem mass_iterated_total {G : Type} [MeasurableSpace G] (μ : Measure G) (w : G → ℝ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (u : G → V) (d : ℕ) (hp : ∀ k x,
    Positive.Nonnegative (B k x x)) (h0 : MassFinite μ w (B 0) u) (h : ∀ k, MassFinite μ w (B k) u
    → MassFinite μ w (B (k+1)) u ∧ ((k:ℝ)+1)*massTotal μ w (B (k+1)) u ≤
    (((k:ℝ)+1)+(d:ℝ))*massTotal μ w (B k) u) :
    ∀ k, MassFinite μ w (B k) u ∧ massTotal μ w (B k) u ≤ ((k:ℝ)+1)^d * massTotal μ w (B 0) u := by
  exact mass_uniform_iteration μ w B u d (fun k ↦ mass_total_nonnegative μ w (hp k) u) (mass_all_finite μ w B u d h0 h) h

theorem mass_ladder_identity {G : Type} {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E :
    Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (hm : Minors (unshift
    E)) (hab : ∀ i j, a i ≠ b j) (ht : blockSum E b = -blockSum E a) (B : Positive.Form V) (k : ℕ)
    (hk : ∀ x y, (ladderForm (fun i j ↦ E (b j) (a i)) B k) x (blockSum E a y) = (ladderWeight p q
    k : ℂ) * (ladderForm (fun i j ↦ E (b j) (a i)) B k) x y) (u : G → V) (g : G) :
    (∑ i, ∑ j, massDifference ((k:ℝ)+1) (ladderForm (fun i j ↦ E (b j) (a i)) B k) (E (a i) (b
      j)) (E (b j) (a i)) u g) = (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1) * massDiagonal
      (ladderForm (fun i j ↦ E (b j) (a i)) B (k+1)) u g - 2*((k:ℝ)+1)*((ladderWeight p q k +
      (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2)) * massDiagonal (ladderForm (fun i j ↦ E (b j)
      (a i)) B k) u g := by
  have hh := mass_difference_sum (ladderForm (fun i j ↦ E (b j) (a i)) B k) (fun i j ↦ E (a i) (b j)) (fun i j ↦ E (b j) (a i)) ((k:ℝ)+1) u g
  rw [mass_diagonal_forward] at hh
  refine hh.trans ?_
  exact mass_difference_algebra _ _ _ _ _ _ _ rfl (mass_reverse_sum hm hab ht hk (u g))

theorem mass_ladder_properties {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin
    n} (B : Positive.Form V) (k : ℕ) (h : LadderLevel E a b k (ladderForm (fun i j ↦ E (b j) (a i))
    B k)) :
    (Continuous fun z : V × V ↦ (ladderForm (fun i j ↦ E (b j) (a i)) B k) z.1 z.2) ∧ (∀ x,
      Positive.Nonnegative ((ladderForm (fun i j ↦ E (b j) (a i)) B k) x x)) ∧ (∀ x y,
      (ladderForm (fun i j ↦ E (b j) (a i)) B k) x (blockSum E a y) = (ladderWeight p q k : ℂ) *
      (ladderForm (fun i j ↦ E (b j) (a i)) B k) x y) := by exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem mass_single_estimate  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {C : ℝ} (hC : 0 ≤
    C) {X : Action G} (ho : ∀ v, Continuous fun g ↦ X.act g v) {B : Positive.Form X.V} (hc :
    Continuous fun z : X.V × X.V ↦ B z.1 z.2) (hb : ∀ x, Positive.Nonnegative (B x x)) (R F :
    Module.End ℂ X.V) (hR : Continuous R) (hF : Continuous F) (hP : MassLine X w C (R+F)) (hQ :
    MassLine X w C (Complex.I • (R-F))) (v : X.V) (N : ℝ) (hN : 0 ≤ N) (hi : MassFinite μ w B (fun
    g ↦ X.act g v)) :
    (∫ g, cutWeight w δ g^2 * massDifference N B R F (fun g ↦ X.act g v) g ∂μ) ≤ 4*C^2*N^2 *
      massTotal μ w B (fun g ↦ X.act g v) := by
  apply mass_difference_absorb μ B (fun g ↦ X.act g v) R F w δ N C hN
  · exact mass_weighted_real μ hw hp hk hd hC ho hc hb hF (mass_line_add R F hR hF) hP v
  · exact mass_weighted_imag μ hw hp hk hd hC ho hc hb hF (mass_line_sub R F hR hF) hQ v
  · exact mass_absorb_integral μ hw hp hk hd hc hb (ho v) F hF N C hi
      (mass_pointwise_young B hb (fun g ↦ X.act g v) F N C w (cutWeight w δ))
  · exact mass_difference_integral μ hw hp hk hd hc hb (ho v) R F hR hF N

theorem mass_sum_estimate  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ
    V] {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) {u : G → V} (hu :
    Continuous u) {p q : ℕ} (R F : Fin p → Fin q → Module.End ℂ V) (hr : ∀ i j, Continuous (R i j))
    (hf : ∀ i j, Continuous (F i j)) (N : ℝ) (T : ℝ) (h : ∀ i j, (∫ g, cutWeight w δ g ^ 2 *
    massDifference N B (R i j) (F i j) u g ∂μ) ≤ T) :
    (∫ g, cutWeight w δ g ^ 2 * (∑ i, ∑ j, massDifference N B (R i j) (F i j) u g) ∂μ) ≤
      ((p:ℝ)*(q:ℝ)) * T := by
  apply mass_array_estimate μ B R F N u (cutWeight w δ) T _ h
  intro i j
  exact mass_cut_square_integrable μ hw hk hd (mass_difference_continuous hc hu (R i j) (F i j) (hr i j) (hf i j) N)

theorem mass_total_interval  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {δ : ℝ} (hd : 0 < δ) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ
    V] {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hb : ∀ x,
    Positive.Nonnegative (B x x)) {u : G → V} (hu : Continuous u) (hi : MassFinite μ w B u) :
    0 ≤ massTotal μ w B u ∧ massTotal μ (cutWeight w δ) B u ≤ massTotal μ w B u := by
  exact ⟨mass_total_nonnegative μ w hb u, mass_total_le μ hw hp hk hd hc hb hu hi⟩

theorem mass_truncated_scalar (p q k : ℕ) (C : ℝ) (d : ℕ) (hd : (1+2*(2 * ((max p q : ℕ):ℝ) + ((max
    p q : ℕ):ℝ)^2)+4*((p:ℝ)*(q:ℝ))*C^2) ≤ (d:ℝ)) {I J A : ℝ} (hi : 0 ≤ I) (ha : A ≤ I) (h :
    (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1)*J - 2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2) *
    (ladderWeight p q k + (q:ℝ)/2))*A ≤ ((p:ℝ)*(q:ℝ))*(4*C^2*((k:ℝ)+1)^2*I)) :
    J ≤ ((((k:ℝ)+1)+(d:ℝ))*I)/((k:ℝ)+1) := by
  exact mass_cut_recurrence p q k C d hd hi (mass_collect_weights p q k C ha h)

end BMSZ.Theory.Paper.JAMS
