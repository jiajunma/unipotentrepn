import CombUnipotent.Theory.JAMSSeriesProof
import CombUnipotent.Theory.JAMSSeriesInvariance

/-! # A positive definite metric from compact decay -/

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

theorem unitary_of_compact_decay {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) (hs : X.Simple) [MeasurableSpace (Unitary cv z)] [BorelSpace
    (Unitary cv z)] (μ : Measure (Unitary cv z)) [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p → Fin
    (z.1+z.2)} {b : Fin q → Fin (z.1+z.2)} (ho : SeriesBlocks cv z a b) (B : Positive.Form X.V) (hl
    : ∀ n, LadderLevel (fun i j ↦ d (generator i j)) a b n ((ladderForm (fun i j ↦ d (generator (b
    j) (a i))) B) n)) (h0 : ∀ i j x y, B x (d (generator (a i) (b j)) y) = 0) (hr : ∀ (n : ℕ) i j x
    y, (ladderForm (fun i j ↦ d (generator (b j) (a i))) B) (n+1) (d (generator (a i) (b j)) x) y =
    -(ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n x (d (generator (b j) (a i)) y)) (hlf :
    ∀ (n : ℕ) i j x y, (ladderForm (fun i j ↦ d (generator (b j) (a i))) B) (n+1) x (d (generator
    (a i) (b j)) y) = -(ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n (d (generator (b j)
    (a i)) x) y) (hx : (∃ x, 0 < (B x x).re)) (hi : ∀ C, IsCompact C → CompactRapidDecay (fun n ↦
    orbitIntegral X μ C ((ladderForm (fun i j ↦ d (generator (b j) (a i))) B) n))) :
    UnitaryLift.Unitarizable X := by
  obtain ⟨C, hC, h1⟩ := series_signed_neighborhood cv z
  let F := fun (i : Fin p) (j : Fin q) ↦ d (generator (b j) (a i))
  let R := ladderForm F B
  have hb (n : ℕ) : Continuous (fun z : X.V × X.V ↦ R n z.1 z.2) := (hl n).1
  have hp (n : ℕ) : ∀ x, Positive.Nonnegative (R n x x) := (hl n).2.1
  obtain ⟨D, he, hcD, hpD, P, hcP, hpP, hxP, htend⟩ :=
    series_limit_form ht μ C hC h1 R hb hp hx (hi C hC)
  have tail := series_ladder_tail (X := X) (d := d) ho B hl h0 hr hlf
  have hline := series_invariance_of_tails ht hd μ C hC R hb hp (hi C hC) D he hcD hpD P htend hpP tail
  exact series_unitary_of_lines ht hs P hpP hcP hxP hline

end BMSZ.Theory.Paper.JAMS
