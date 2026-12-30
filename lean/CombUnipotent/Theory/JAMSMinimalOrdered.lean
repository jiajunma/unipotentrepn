import CombUnipotent.Theory.JAMSMinimalApplication
import CombUnipotent.Theory.JAMSMinimalMixed

/-! # Unitarity for either order of the signed blocks -/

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
open BMSZ.Theory.UnitaryLift
open scoped Matrix
open BMSZ.Theory.Paper.JAMS.Highest

theorem minimal_of_even_indefinite (hmin : ∀ (z : Signs), 0 < z.1 → 0 < z.2 → 3 ≤ z.1+z.2 →
    (z.1+z.2)%2 = 0 → ∀ X : Action (Unitary true z), SpecialUnitary true z [z.1+z.2-1,1] X →
    UnitaryLift.Unitarizable X) {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} (h :
    SpecialUnitary cv z [z.1+z.2-1,1] X) :
    UnitaryLift.Unitarizable X := by
  by_cases hn : 3 ≤ z.1 + z.2
  · obtain ⟨hp, hq, _, _⟩ := minimal_indefinite_parameters h
    obtain ⟨rfl, hev⟩ := minimal_large_cover hn h
    exact hmin z hp hq hn hev X h
  exact unitary_total_at_most_two hn h

theorem minimal_ordered_unitary {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) (hs : X.Simple) [MeasurableSpace (Unitary cv z)] [BorelSpace
    (Unitary cv z)] (μ : Measure (Unitary cv z)) [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p → Fin
    (z.1+z.2)} {b : Fin q → Fin (z.1+z.2)} (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (ho : SeriesBlocks cv z a b) (hop : ∀ i j, Covariant.sign
    (finSumFinEquiv.symm (a i) : Fin z.1 ⊕ Fin z.2) = -Covariant.sign (finSumFinEquiv.symm (b j) :
    Fin z.1 ⊕ Fin z.2)) (hr : Relations (fun i j ↦ d (generator i j))) (hm : Minors (unshift (fun i
    j ↦ d (generator i j)))) (hz : blockSum (fun i j ↦ d (generator i j)) b = -blockSum (fun i j ↦
    d (generator i j)) a) (he : ∀ i j, Continuous (d (generator i j))) (B : Positive.Form X.V) (hc
    : Continuous (fun z : X.V × X.V ↦ B z.1 z.2)) (hp : (∀ x, Positive.Nonnegative (B x x))) (hx :
    (∃ x, 0 < (B x x).re)) (hA : BlockAdjoints (fun i j ↦ d (generator i j)) a B) (hB :
    BlockAdjoints (fun i j ↦ d (generator i j)) b B) (hw : ∀ x y, B x (blockSum (fun i j ↦ d
    (generator i j)) a y) = ((((max p q : ℕ) : ℝ) / 2 : ℝ) : ℂ) * B x y) (h0 : ∀ i j x y, B x (d
    (generator (a i) (b j)) y) = 0) :
    UnitaryLift.Unitarizable X := by
  apply minimal_unitary_of_bounds ht hd hs μ ha hb hab ho hr hm hz he B hc hp hx hA hB hw h0
  intro hl
  refine minimal_compact_bounds (a := a) (b := b) ht hd μ hab hm hz he B hc hp hl ?_
  intro k
  obtain ⟨w,hwc,hwp,hk,hi,C,hC,hf⟩ := minimal_family_lines (a := a) (b := b) hd μ
    (fun i j u ↦ minimal_mixed_skew (cv := cv) (z := z) (a i) (b j) u (hop i j)) k
  refine ⟨w,hwc,hwp,hk,hi,C,hC,?_,?_⟩
  · exact minimal_real_lines (X := X) (d := d) (a := a) (b := b) w C hf
      (fun i j ↦ minimal_real_action (X := X) (d := d) (a i) (b j))
  · exact minimal_imaginary_lines (X := X) (d := d) (a := a) (b := b) w C hf
      (fun i j ↦ minimal_imaginary_action (X := X) (d := d) (a i) (b j))

end BMSZ.Theory.Paper.JAMS
