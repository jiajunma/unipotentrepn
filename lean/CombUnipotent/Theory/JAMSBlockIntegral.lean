import CombUnipotent.Theory.JAMSMassBlocks

/-! # A uniform exponent for the mass of every level -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem block_integral_bound {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {C : ℝ} (hC : 0 ≤ C) {X : Action G}
    (ho : ∀ v, Continuous fun g ↦ X.act g v) {p q n : ℕ} {E : Fin n → Fin n → Module.End ℂ X.V} {a
    : Fin p → Fin n} {b : Fin q → Fin n} (hm : Minors (unshift E)) (hab : ∀ i j, a i ≠ b j) (ht :
    blockSum E b = -blockSum E a) (he : ∀ i j, Continuous (E i j)) (hP : ∀ i j, MassLine X w C ((E
    (a i) (b j)) + (E (b j) (a i)))) (hQ : ∀ i j, MassLine X w C (Complex.I • ((E (a i) (b j)) - (E
    (b j) (a i))))) {B : Positive.Form X.V} (hL : ∀ k, LadderLevel E a b k (ladderForm (fun i j ↦ E
    (b j) (a i)) B k)) :
    ∃ d : ℕ, ∀ v : X.V, MassFinite μ w B (fun g ↦ X.act g v) → ∀ k, MassFinite μ w (ladderForm
      (fun i j ↦ E (b j) (a i)) B k) (fun g ↦ X.act g v) ∧ massTotal μ w (ladderForm (fun i j ↦
      E (b j) (a i)) B k) (fun g ↦ X.act g v) ≤ ((k:ℝ)+1)^d * massTotal μ w B (fun g ↦ X.act g
      v) := by
  obtain ⟨d, hd⟩ := mass_choose_exponent p q C
  refine ⟨d, ?_⟩
  intro v h0
  apply mass_ladder_iteration μ w B hL (fun g ↦ X.act g v) d h0
  intro k hi
  apply mass_next_finite μ hw hp hk B hL (ho v) k d hi
  intro δ hδ
  apply mass_truncated_bound μ hw hp hk B hL (ho v) k hδ C d hd hi
  obtain ⟨hr, hf'⟩ := mass_entries_continuous he a b
  obtain ⟨hf, hg⟩ := mass_both_levels μ hw hp hk hδ B hL (ho v) k
  rw [← mass_block_integral μ hm hab ht B k (hL k).2.2.1 (fun g ↦ X.act g v) (cutWeight w δ) hf hg]
  exact mass_integrate_lines μ hw hp hk hδ hC ho (hL k).1 (hL k).2.1
    (fun i j ↦ E (a i) (b j)) (fun i j ↦ E (b j) (a i)) hr hf' hP hQ v
    ((k : ℝ) + 1) (by positivity) hi

theorem mass_absorbed_inequality  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) (hp : ∀ g,
    0 < w g) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) {C : ℝ} (hC : 0 ≤ C) {X : Action G}
    (ho : ∀ v, Continuous fun g ↦ X.act g v) {p q n : ℕ} {E : Fin n → Fin n → Module.End ℂ X.V} {a
    : Fin p → Fin n} {b : Fin q → Fin n} (hm : Minors (unshift E)) (hab : ∀ i j, a i ≠ b j) (ht :
    blockSum E b = -blockSum E a) (he : ∀ i j, Continuous (E i j)) (hP : ∀ i j, MassLine X w C ((E
    (a i) (b j)) + (E (b j) (a i)))) (hQ : ∀ i j, MassLine X w C (Complex.I • ((E (a i) (b j)) - (E
    (b j) (a i))))) {B : Positive.Form X.V} (hL : ∀ k, LadderLevel E a b k (ladderForm (fun i j ↦ E
    (b j) (a i)) B k)) {δ : ℝ} (hδ : 0 < δ) (v : X.V) (k : ℕ) (hi : MassFinite μ w (ladderForm (fun
    i j ↦ E (b j) (a i)) B k) (fun g ↦ X.act g v)) :
    (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1) * massTotal μ (cutWeight w δ) (ladderForm (fun i j ↦
      E (b j) (a i)) B (k+1)) (fun g ↦ X.act g v) - 2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2)
      * (ladderWeight p q k + (q:ℝ)/2)) * massTotal μ (cutWeight w δ) (ladderForm (fun i j ↦ E
      (b j) (a i)) B k) (fun g ↦ X.act g v) ≤ ((p:ℝ)*(q:ℝ)) * (4*C^2*((k:ℝ)+1)^2*massTotal μ w
      (ladderForm (fun i j ↦ E (b j) (a i)) B k) (fun g ↦ X.act g v)) := by
  obtain ⟨hr, hf'⟩ := mass_entries_continuous he a b
  obtain ⟨hf, hg⟩ := mass_both_levels μ hw hp hk hδ B hL (ho v) k
  rw [← mass_block_integral μ hm hab ht B k (hL k).2.2.1
    (fun g ↦ X.act g v) (cutWeight w δ) hf hg]
  exact mass_integrate_lines μ hw hp hk hδ hC ho (hL k).1 (hL k).2.1
    (fun i j ↦ E (a i) (b j)) (fun i j ↦ E (b j) (a i)) hr hf' hP hQ v
    ((k : ℝ) + 1) (by positivity) hi

end BMSZ.Theory.Paper.JAMS
