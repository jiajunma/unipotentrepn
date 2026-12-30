import CombUnipotent.Theory.JAMSCompactUnitarity
import CombUnipotent.Theory.JAMSSuccessiveForms
import CombUnipotent.Theory.JAMSGenuineExtremalForm
import CombUnipotent.Theory.JAMSMinimalDirections

/-! # The two block orders, the normalized levels and Haar measure -/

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

theorem minimal_distinct_endpoints {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V)
    (T : Module.End ℂ V) (r : ℝ) (hr : 0 < r) (hx : ∃ x, 0 < (B x x).re) (hp : ∀ x y, B x (T y) =
    (r:ℂ) * B x y) :
    ¬ ∀ x y, B x (T y) = ((-r : ℝ) : ℂ) * B x y := by
  intro hn
  obtain ⟨x, hx⟩ := hx
  have he := congrArg Complex.re ((hp x x).symm.trans (hn x x))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  nlinarith [mul_pos hr hx]

theorem minimal_ladder_identities {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b :
    Fin q → Fin (z.1+z.2)} (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a
    i ≠ b j) (hr : Relations (fun i j ↦ d (generator i j))) (hm : Minors (unshift (fun i j ↦ d
    (generator i j)))) (hz : blockSum (fun i j ↦ d (generator i j)) b = -blockSum (fun i j ↦ d
    (generator i j)) a) (he : ∀ i j, Continuous (d (generator i j))) (B : Positive.Form X.V) (hc :
    Continuous (fun z : X.V × X.V ↦ B z.1 z.2)) (hp : (∀ x, Positive.Nonnegative (B x x))) (hA :
    BlockAdjoints (fun i j ↦ d (generator i j)) a B) (hB : BlockAdjoints (fun i j ↦ d (generator i
    j)) b B) (hw : ∀ x y, B x (blockSum (fun i j ↦ d (generator i j)) a y) = ((((max p q : ℕ) : ℝ)
    / 2 : ℝ) : ℂ) * B x y) (h0 : ∀ i j x y, B x (d (generator (a i) (b j)) y) = 0) :
    (∀ n, LadderLevel (fun i j ↦ d (generator i j)) a b n ((ladderForm (fun i j ↦ d (generator
      (b j) (a i))) B) n)) ∧ (∀ (n : ℕ) i j x y, (ladderForm (fun i j ↦ d (generator (b j) (a
      i))) B) (n+1) (d (generator (a i) (b j)) x) y = -(ladderForm (fun i j ↦ d (generator (b j)
      (a i))) B) n x (d (generator (b j) (a i)) y)) ∧ (∀ (n : ℕ) i j x y, (ladderForm (fun i j ↦
      d (generator (b j) (a i))) B) (n+1) x (d (generator (a i) (b j)) y) = -(ladderForm (fun i
      j ↦ d (generator (b j) (a i))) B) n (d (generator (b j) (a i)) x) y) := by
  obtain ⟨hl, hcross⟩ := successive_forms hr ha hb hab he hm hz hc hp hw hA hB h0
  exact ⟨hl, hcross, successive_forms_reverse hr ha hb hab hm hz hp hw hA hB h0⟩

theorem minimal_negative_transfers {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b :
    Fin q → Fin (z.1+z.2)} (B : Positive.Form X.V) (hz : blockSum (fun i j ↦ d (generator i j)) b =
    -blockSum (fun i j ↦ d (generator i j)) a) (hw : ∀ x y, B x (blockSum (fun i j ↦ d (generator i
    j)) a y) = ((-(((max p q : ℕ) : ℝ) / 2 : ℝ) : ℝ) : ℂ) * B x y) :
    ∀ x y, B x (blockSum (fun i j ↦ d (generator i j)) b y) = ((((max q p : ℕ) : ℝ) / 2 : ℝ) :
      ℂ) * B x y := by
  intro x y
  rw [hz, LinearMap.neg_apply, map_neg, hw, Complex.ofReal_neg, neg_mul, neg_neg, max_comm p q]

theorem minimal_reverse_order {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b :
    Fin q → Fin (z.1+z.2)} (ho : SeriesBlocks cv z a b) (hab : ∀ i j, a i ≠ b j) (hz : blockSum
    (fun i j ↦ d (generator i j)) b = -blockSum (fun i j ↦ d (generator i j)) a) :
    (∀ j i, b j ≠ a i) ∧ blockSum (fun i j ↦ d (generator i j)) a = -blockSum (fun i j ↦ d
      (generator i j)) b ∧ SeriesBlocks cv z b a := by
  refine ⟨fun j i ↦ (hab i j).symm, ?_, series_reverse_blocks ho⟩
  rw [hz, neg_neg]

theorem minimal_standard_order (cv : Bool) (z : Signs) :
    Function.Injective (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) ∧
      Function.Injective (fun j : Fin z.2 ↦ finSumFinEquiv (Sum.inr j : Fin z.1 ⊕ Fin z.2)) ∧ (∀
      i j, (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) i ≠ (fun j : Fin
      z.2 ↦ finSumFinEquiv (Sum.inr j : Fin z.1 ⊕ Fin z.2)) j) ∧ SeriesBlocks cv z (fun i : Fin
      z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) (fun j : Fin z.2 ↦ finSumFinEquiv
      (Sum.inr j : Fin z.1 ⊕ Fin z.2)) := by
  obtain ⟨ha, hb, hab⟩ := signed_block_indices z
  exact ⟨ha, hb, hab, series_standard_blocks cv z⟩

theorem minimal_with_haar {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} (h : ∀
    [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z)),
    μ.IsHaarMeasure → UnitaryLift.Unitarizable X) :
    UnitaryLift.Unitarizable X := by
  letI : MeasurableSpace (Unitary cv z) := borel _
  letI : BorelSpace (Unitary cv z) := ⟨rfl⟩
  letI : LocallyCompactSpace (Unitary cv z) := signed_group_locally_compact (cv, z)
  exact h (Measure.haar (G := Unitary cv z)) inferInstance

end BMSZ.Theory.Paper.JAMS
