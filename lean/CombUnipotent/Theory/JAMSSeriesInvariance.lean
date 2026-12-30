import CombUnipotent.Theory.JAMSSeriesMotion
import CombUnipotent.Theory.JAMSSeriesAverage
import CombUnipotent.Theory.JAMSSeriesIsometry

/-! # Flow invariance and passage to the full signed group -/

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

theorem series_invariance_of_tails {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)]
    (μ : Measure (Unitary cv z)) [IsFiniteMeasureOnCompacts μ] (C : Set (Unitary cv z)) (hC :
    IsCompact C) (B : ℕ → Positive.Form X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2)
    (hp : ∀ n x, Positive.Nonnegative (B n x x)) (hi : CompactRapidDecay (fun n ↦ orbitIntegral X μ
    C (B n))) (D : ℕ → Positive.Form X.V) (he : ∀ n x y, D n x y = meanPair μ C (operators X) (B n)
    x y) (hc : ∀ n, Continuous (fun z : X.V × X.V ↦ D n z.1 z.2)) (hpD : ∀ n x,
    Positive.Nonnegative (D n x x)) (P : Positive.Form X.V) (hl : ∀ x, Tendsto (fun n ↦ (levelSum D
    n x x).re) atTop (𝓝 (P x x).re)) (hpP : (∀ x, Positive.Nonnegative (P x x))) (hg : ∀ M : ℝ, 0 ≤
    M → ∃ L : ℝ, 0 ≤ L ∧ ∀ A : Signature.Sq (cv,z), formSkew (cv,z) A → (∀ i j, ‖unitaryColumns cv
    z A i j‖ ≤ M) → ∀ (n : ℕ) (x : X.V), |levelSlope B n (signedAction X d A) x| ≤ L * (((n:ℝ)+1)^2
    * ((B n x x).re + (B (n+1) x x).re))) :
    FixedOnLines X P := by
  apply series_line_polarization hpP
  intro c hc'
  obtain ⟨A, M, hs, h, hM, hG⟩ := series_signed_control hd c hc' C hC
  obtain ⟨L, hL, hpw⟩ := hg M hM
  have ho := series_signed_integral ht hd μ C hC B hb D he A hs
  have hb' := series_signed_estimate ht μ C hC B hb D A ho M L hG hpw
  have hv := series_signed_vanishes (X := X) (d := d) μ C hC B hp hi D A L hL hb'
  exact series_signed_constant ht D hc hpD P hl c hc' A h hv

theorem series_unitary_of_lines {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (hs :
    X.Simple) (B : Positive.Form X.V) (hp : (∀ x, Positive.Nonnegative (B x x))) (hb : Continuous
    (fun z : X.V × X.V ↦ B z.1 z.2)) (hx : (∃ x, 0 < (B x x).re)) (hli : FixedOnLines X B) :
    UnitaryLift.Unitarizable X := by
  letI : CompactSpace ↥(compactPart (cv,z)) := compact_part_compact (cv,z)
  letI : MeasurableSpace ↥(compactPart (cv,z)) := borel _
  haveI : BorelSpace ↥(compactPart (cv,z)) := ⟨rfl⟩
  obtain ⟨μ, hf, hpos, hr⟩ := series_right_measure (K := ↥(compactPart (cv,z)))
  haveI : IsFiniteMeasureOnCompacts μ := hf
  haveI : μ.IsOpenPosMeasure := hpos
  haveI : μ.IsMulRightInvariant := hr
  obtain ⟨D, he⟩ := series_compact_average ht μ B hb hp
  obtain ⟨hcD, hpD⟩ := series_compact_regular ht μ B hb hp D he
  have hxD := series_compact_detects ht μ B hb hp hx D he
  have hL := series_compact_lines μ B hli D he
  have hK := series_average_invariance (X := X) μ (includeCompact (cv,z)) (B := B) D he
  exact series_unitary_simple hpD hcD hxD hs (series_from_polar hL hK)

end BMSZ.Theory.Paper.JAMS
