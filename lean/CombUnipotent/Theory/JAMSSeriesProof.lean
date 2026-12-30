import CombUnipotent.Theory.JAMSSeriesConvergence
import CombUnipotent.Theory.JAMSSeriesIsometry
import CombUnipotent.Theory.JAMSSeriesTail

/-! # The limiting form and the pointwise bound on finite derivatives -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology

theorem series_ladder_tail {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q → Fin
    (z.1+z.2)} (ho : SeriesBlocks cv z a b) (B : Positive.Form X.V) (hl : ∀ n, LadderLevel (fun i j
    ↦ d (generator i j)) a b n ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n)) (h0 : ∀ i
    j x y, B x (d (generator (a i) (b j)) y) = 0) (hr : ∀ (n : ℕ) i j x y, (ladderForm (fun i j ↦ d
    (generator (b j) (a i))) B) (n+1) (d (generator (a i) (b j)) x) y = -(ladderForm (fun i j ↦ d
    (generator (b j) (a i))) B) n x (d (generator (b j) (a i)) y)) (hlf : ∀ (n : ℕ) i j x y,
    (ladderForm (fun i j ↦ d (generator (b j) (a i))) B) (n+1) x (d (generator (a i) (b j)) y) =
    -(ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n (d (generator (b j) (a i)) x) y) :
    ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧ ∀ A : Signature.Sq (cv,z), formSkew (cv,z) A → (∀ i j,
      ‖unitaryColumns cv z A i j‖ ≤ M) → ∀ (n : ℕ) (x : X.V), |levelSlope (ladderForm (fun i j ↦
      d (generator (b j) (a i))) B) n (signedAction X d A) x| ≤ L * (((n:ℝ)+1)^2 * (((ladderForm
      (fun i j ↦ d (generator (b j) (a i))) B) n x x).re + ((ladderForm (fun i j ↦ d (generator
      (b j) (a i))) B) (n+1) x x).re)) := by
  intro M hM
  refine ⟨2 * M * ((p : ℝ) * (q : ℝ) + (((max p q : ℕ) : ℝ) + 1) ^ 2), by positivity, ?_⟩
  intro A hs ha n x
  refine series_last_two_levels (X := X) (d := d) (a := a) (b := b) B hl A hM ?_ n x
  intro k y
  let F := fun (i : Fin p) (j : Fin q) ↦ d (generator (b j) (a i))
  rw [series_block_slope (X := X) (d := d) ho (ladderForm F B) hl A hs k y]
  exact series_mixed_slope (X := X) (d := d) (a := a) (b := b) (ladderForm F B)
    (fun m ↦ (hl m).2.1) h0 hr hlf A hM ha k y

theorem series_limit_form {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) [MeasurableSpace (Unitary
    cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z)) [μ.IsHaarMeasure] (C : Set
    (Unitary cv z)) (hC : IsCompact C) (h1 : C ∈ 𝓝 1) (B : ℕ → Positive.Form X.V) (hb : ∀ n,
    Continuous fun z : X.V × X.V ↦ B n z.1 z.2) (hp : ∀ n x, Positive.Nonnegative (B n x x)) (hx :
    (∃ x, 0 < (B 0 x x).re)) (hi : CompactRapidDecay (fun n ↦ orbitIntegral X μ C (B n))) :
    ∃ D : ℕ → Positive.Form X.V, (∀ n x y, D n x y = meanPair μ C (operators X) (B n) x y) ∧ (∀
      n, Continuous (fun z : X.V × X.V ↦ D n z.1 z.2)) ∧ (∀ n x, Positive.Nonnegative (D n x x))
      ∧ ∃ P : Positive.Form X.V, Continuous (fun z : X.V × X.V ↦ P z.1 z.2) ∧ (∀ x,
      Positive.Nonnegative (P x x)) ∧ (∃ x, 0 < (P x x).re) ∧ ∀ x, Tendsto (fun n ↦ (levelSum D
      n x x).re) atTop (𝓝 (P x x).re) := by
  haveI : FirstCountableTopology X.V := ht.2.1
  obtain ⟨D, he⟩ := series_integrated_levels ht μ C hC B hb hp
  obtain ⟨hcD, hpD⟩ := series_level_regular ht μ C hC B hb hp D he
  have hs := series_level_detects ht μ C hC h1 B hb hp hx D he
  have hdiag (n : ℕ) (x : X.V) : (D n x x).re = orbitIntegral X μ C (B n) x := by
    rw [he]
    exact series_mean_diagonal μ hC ht.2.2.2.1 (hb n) x
  have hr := series_decay_on_means (X := X) μ C B D hdiag hi
  exact ⟨D, he, hcD, hpD, series_metric_limit D hcD hpD hs hr⟩

end BMSZ.Theory.Paper.JAMS
